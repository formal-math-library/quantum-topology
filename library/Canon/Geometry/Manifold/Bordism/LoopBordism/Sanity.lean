import Canon.Geometry.Manifold.Bordism.FramedTwo.Sanity
import Canon.Geometry.Manifold.Bordism.LoopBordism
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section

open Set Matrix unitInterval Real Filter Topology
open scoped ContDiff

namespace Bordism

open OrthoFramedArcs PlanarSurfaceBordism

/-- `rotationPath n` starts at the identity. -/
private theorem rotationPath_start (n : ℤ) : rotationPath n 0 = 1 := by
  apply Subtype.ext
  show rotationMatrix (2 * π * n * ((0 : I) : ℝ)) = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- `rotationPath n` ends at the identity (`n` full turns). -/
private theorem rotationPath_end (n : ℤ) : rotationPath n 1 = 1 := by
  apply Subtype.ext
  have hc : cos (2 * π * n) = 1 := by
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring]; exact cos_int_mul_two_pi n
  have hs : sin (2 * π * n) = 0 := by
    rw [show 2 * π * (n : ℝ) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring]; exact sin_int_mul_pi _
  show rotationMatrix (2 * π * n * ((1 : I) : ℝ)) = 1
  rw [Set.Icc.coe_one, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix, hc, hs]

/-- The incoming end (`t = 0`) of an interval `pt₊ → pt₊`. -/
private def startEnd :
    {x : Unit × Bool // (if x.2 then ArcEnd.outgoing else .incoming) = .incoming} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨((), false), rfl⟩
  left_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> first | rfl | exact absurd h (by decide)
  right_inv _ := rfl

/-- The outgoing end (`t = 1`) of an interval `pt₊ → pt₊`. -/
private def finishEnd :
    {x : Unit × Bool // (if x.2 then ArcEnd.outgoing else .incoming) = .outgoing} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨((), true), rfl⟩
  left_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> first | rfl | exact absurd h (by decide)
  right_inv _ := rfl

/-- `1/4 ∈ [0,1]`. -/
private def quarterTime : I := ⟨1 / 4, by norm_num⟩

/-- A function that is smooth at `p` is continuous near `p`. -/
private theorem eventually_continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {p : E} (hd : ContDiffAt ℝ ∞ h p) : ∀ᶠ q in 𝓝 p, ContinuousAt h q :=
  ((hd.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun _ hq =>
    hq.continuousAt

/-- A functional that is not zero is positive somewhere. -/
private theorem exists_fderiv_pos {L : (Fin 2 → ℝ) →L[ℝ] ℝ} (h : L ≠ 0) : ∃ v, 0 < L v := by
  by_contra! hn
  refine h (ContinuousLinearMap.ext fun v => le_antisymm (hn v) ?_)
  have := hn (-v)
  rwa [map_neg, neg_nonpos] at this

/-- A function with value `0` and positive derivative at `0` is positive to the right of `0`. -/
private theorem eventually_pos_of_hasDerivAt {f : ℝ → ℝ} {d : ℝ} (h0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hpos : 0 < d) : ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin]
    with t ht ht0
  have ht0 : 0 < t := ht0
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
  exact (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht

/-- A smooth boundary point of a region is a limit of interior points. -/
theorem IsSmoothBoundaryAt.mem_closure_interior {W A : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ}
    (h : IsSmoothBoundaryAt W A p) (hp : p ∈ A) : p ∈ closure (interior W) := by
  obtain ⟨h, hd, h0, hev⟩ := h
  have hp0 : h p = 0 := hev.self_of_nhds.2.1 hp
  obtain ⟨v, hv⟩ := exists_fderiv_pos h0
  have hl : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos := eventually_pos_of_hasDerivAt (by simpa using hp0)
    ((hd.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v) hv
  have hcont := eventually_continuousAt hd
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [hpos, hl.eventually hcont, hl.eventually hev.eventually_nhds] with t ht hc hq
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hc.eventually (lt_mem_nhds ht), hq] with r hr hr'
  exact hr'.1.2 hr.le

/-- So is a cusp. -/
theorem IsCuspAt.mem_closure_interior {W A B : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ}
    (h : IsCuspAt W A B p) : p ∈ closure (interior W) := by
  obtain ⟨e, f, g, hf, hg, hf0, hg0, -, -, hfg, hev⟩ := h
  have hl : Tendsto (fun s : ℝ => ((s, (f s + g s) / 2) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have := (continuousAt_id (x := (0 : ℝ))).prodMk
      ((hf.continuousAt.add hg.continuousAt).div_const 2)
    simpa [ContinuousAt, hf0, hg0] using this
  have hle : Tendsto (fun s : ℝ => p + e (s, (f s + g s) / 2)) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous fun x => p + e x := by fun_prop
    have h := (hc.tendsto (0, 0)).comp hl
    rwa [Prod.mk_zero_zero, map_zero, add_zero] at h
  refine mem_closure_of_tendsto hle ?_
  filter_upwards [hfg, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_continuousAt hf),
    nhdsWithin_le_nhds (eventually_continuousAt hg), hl.eventually hev.eventually_nhds]
    with s hs hs0 hfs hgs hW
  have hs0 : 0 < s := hs0
  have hfs' : ContinuousAt (fun x : ℝ × ℝ => f x.1) (s, (f s + g s) / 2) :=
    ContinuousAt.comp (f := Prod.fst) hfs continuousAt_fst
  have hgs' : ContinuousAt (fun x : ℝ × ℝ => g x.1) (s, (f s + g s) / 2) :=
    ContinuousAt.comp (f := Prod.fst) hgs continuousAt_fst
  let E := e.toHomeomorph.trans (Homeomorph.addLeft p)
  rw [mem_interior_iff_mem_nhds]
  change W ∈ 𝓝 (E (s, (f s + g s) / 2))
  rw [← E.map_nhds_eq, Filter.mem_map]
  have h0 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, (f s + g s) / 2), 0 < x.1 :=
    continuousAt_fst.eventually (lt_mem_nhds hs0)
  have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, (f s + g s) / 2), f x.1 < x.2 :=
    hfs'.eventually_lt continuousAt_snd (show f s < (f s + g s) / 2 by linarith)
  have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, (f s + g s) / 2), x.2 < g x.1 :=
    continuousAt_snd.eventually_lt hgs' (show (f s + g s) / 2 < g s by linarith)
  filter_upwards [hW, h0, h1, h2] with x hx h0 h1 h2
  exact hx.1.2 ⟨h0.le, h1.le, h2.le⟩

/-- A planar surface bordism is the closure of its interior: it has no isolated points and no
one-dimensional parts. -/
theorem PlanarSurfaceBordism.closure_interior_support (W : PlanarSurfaceBordism) :
    closure (interior W.support) = W.support := by
  refine (closure_minimal interior_subset W.isCompact_support.isClosed).antisymm fun p hp => ?_
  by_cases hi : p ∈ interior W.support
  · exact subset_closure hi
  have hf : p ∈ W.incoming ∪ W.outgoing := W.frontier_support ▸ ⟨subset_closure hp, hi⟩
  by_cases h1 : p ∈ W.incoming
  · by_cases h2 : p ∈ W.outgoing
    · exact (W.isCuspAt p ⟨h1, h2⟩).mem_closure_interior
    · exact (W.isSmoothBoundaryAt_incoming p ⟨h1, h2⟩).mem_closure_interior h1
  · have h2 := hf.resolve_left h1
    exact (W.isSmoothBoundaryAt_outgoing p ⟨h2, h1⟩).mem_closure_interior h2

/-- The incoming and the outgoing boundary meet in finitely many corners. -/
theorem PlanarSurfaceBordism.finite_inter (W : PlanarSurfaceBordism) :
    (W.incoming ∩ W.outgoing).Finite := by
  have hK : IsCompact (W.incoming ∩ W.outgoing) := by
    refine W.isCompact_support.of_isClosed_subset (W.isClosed_incoming.inter W.isClosed_outgoing)
      fun p hp => W.isCompact_support.isClosed.frontier_subset ?_
    rw [W.frontier_support]
    exact .inl hp.1
  by_contra hinf
  obtain ⟨p, hp, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK subset_rfl
  obtain ⟨e, f, g, -, -, hf0, -, -, -, hfg, hev⟩ := W.isCuspAt p hp
  rw [accPt_iff_frequently_nhdsNE] at hacc
  refine hacc ?_
  let E := e.toHomeomorph.trans (Homeomorph.addLeft p)
  have hE : Tendsto E.symm (𝓝 p) (𝓝 0) := by
    have h := E.symm.continuous.tendsto p
    rwa [E.symm_apply_eq.2 (show p = p + e 0 by rw [map_zero, add_zero])] at h
  have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 0, 0 < x.1 → f x.1 < g x.1 :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually (eventually_nhdsWithin_iff.1 hfg)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hE.eventually (hev.and h1))]
    with q hq hx hq'
  refine hq ?_
  have hqE : p + e (E.symm q) = q := E.apply_symm_apply q
  rw [hqE] at hx
  have hA := hx.1.2.1.1 hq'.1
  have hB := hx.1.2.2.1 hq'.2
  have h0 : (E.symm q).1 = 0 := by
    refine (hA.1.eq_or_lt.resolve_right fun h => (hx.2 h).ne ?_).symm
    rw [← hA.2, ← hB.2]
  have h2 : E.symm q = 0 := Prod.ext h0 (by rw [hA.2, h0, hf0]; rfl)
  rw [← hqE, h2, map_zero, add_zero]
  rfl

/-- No incoming boundary is a single point: a boundary is a curve. -/
theorem PlanarSurfaceBordism.incoming_ne_singleton (W : PlanarSurfaceBordism) (p : Fin 2 → ℝ) :
    W.incoming ≠ {p} := by
  intro hW
  have hp : p ∈ W.incoming := hW ▸ rfl
  by_cases ho : p ∈ W.outgoing
  · obtain ⟨e, f, g, hf, -, hf0, -, -, -, -, hev⟩ := W.isCuspAt p ⟨hp, ho⟩
    have hl : Tendsto (fun s : ℝ => ((s, f s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (continuousAt_id (x := (0 : ℝ))).prodMk hf.continuousAt
      rw [ContinuousAt, id, hf0] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hl.eventually hev).and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have h : p + e (s, f s) ∈ W.incoming := hs.2.1.2 ⟨hs0.le, rfl⟩
    rw [hW, mem_singleton_iff, add_eq_left, map_eq_zero_iff _ e.injective] at h
    exact hs0.ne' (congrArg Prod.fst h)
  · obtain ⟨h, hd, h0, hev⟩ := W.isSmoothBoundaryAt_incoming p ⟨hp, ho⟩
    obtain ⟨v, hv⟩ := exists_fderiv_pos h0
    have hp0 : h p = 0 := hev.self_of_nhds.2.1 hp
    have hd' : ∀ v, HasDerivAt (fun t : ℝ => h (p + t • v)) (fderiv ℝ h p v) 0 := fun v =>
      (hd.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    -- `h` is positive on one side of `p` and negative on the other, on the line through `v`
    have hpos := eventually_pos_of_hasDerivAt (by simpa using hp0) (hd' v) hv
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, h (p - t • v) < 0 := by
      have := eventually_pos_of_hasDerivAt (f := fun t : ℝ => -h (p + t • -v)) (by simpa using hp0)
        (hd' (-v)).neg (by simpa using hv)
      simpa [← sub_eq_add_neg] using this
    let w : Fin 2 → ℝ := ![-v 1, v 0]
    have hΦ : Continuous fun x : ℝ × ℝ => p + x.1 • w + x.2 • v := by fun_prop
    have hΦ0 : Tendsto (fun x : ℝ × ℝ => p + x.1 • w + x.2 • v) (𝓝 (0, 0)) (𝓝 p) := by
      simpa using hΦ.tendsto (0, 0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hΦ0.eventually ((eventually_continuousAt hd).and hev))
    have hgood : ∀ s t : ℝ, |s| < ε → |t| < ε → ContinuousAt h (p + s • w + t • v) ∧
        (h (p + s • w + t • v) = 0 → p + s • w + t • v = p) := fun s t hs ht => by
      have := hball (y := (s, t)) (by simpa [Prod.dist_eq] using ⟨hs, ht⟩)
      exact ⟨this.1, fun h0 => by simpa [hW] using this.2.2.2 h0⟩
    obtain ⟨η, ⟨⟨hη1, hη2⟩, hη0⟩, hηε⟩ := ((hpos.and hneg).and self_mem_nhdsWithin |>.and
      (nhdsWithin_le_nhds (gt_mem_nhds hε))).exists
    have hη0 : 0 < η := hη0
    have hηε' : |η| < ε := by rwa [abs_of_pos hη0]
    have hs : ∀ t : ℝ, ContinuousAt h (p + t • v) →
        Tendsto (fun s : ℝ => h (p + s • w + t • v)) (𝓝[>] 0) (𝓝 (h (p + t • v))) := by
      intro t ht
      have hc : Continuous fun s : ℝ => p + s • w + t • v := by fun_prop
      have h1 : Tendsto (fun s : ℝ => p + s • w + t • v) (𝓝 0) (𝓝 (p + t • v)) := by
        simpa using hc.tendsto 0
      exact (ht.tendsto.comp h1).mono_left nhdsWithin_le_nhds
    have hc1 := (hgood 0 η (by simpa) hηε').1
    have hc2 := (hgood 0 (-η) (by simpa) (by simpa)).1
    simp only [zero_smul, add_zero] at hc1 hc2
    obtain ⟨s, ⟨⟨hs1, hs2⟩, hs0⟩, hsε⟩ := ((((hs η hc1).eventually (lt_mem_nhds hη1)).and
      ((hs (-η) hc2).eventually (gt_mem_nhds (by simpa [← sub_eq_add_neg] using hη2)))).and
      self_mem_nhdsWithin |>.and (nhdsWithin_le_nhds (gt_mem_nhds hε))).exists
    have hs0 : 0 < s := hs0
    have hcont : ContinuousOn (fun t : ℝ => h (p + s • w + t • v)) (Icc (-η) η) := fun t ht => by
      refine (ContinuousAt.comp (f := fun t : ℝ => p + s • w + t • v) (hgood s t (by
        rwa [abs_of_pos hs0]) ((abs_le.2 ht).trans_lt hηε)).1 (by fun_prop)).continuousWithinAt
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hs2.le, hs1.le⟩
    have hq := (hgood s t (by rwa [abs_of_pos hs0]) ((abs_le.2 ht).trans_lt hηε)).2 ht0
    rw [add_assoc, add_eq_left] at hq
    have hq0 := congrFun hq 0
    have hq1 := congrFun hq 1
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at hq0 hq1
    have hv0 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
      have : s * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * hq1 - v 1 * hq0
      exact (mul_eq_zero.1 this).resolve_left hs0.ne'
    have hv' : v = 0 := funext <| Fin.forall_fin_two.2
      ⟨sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]),
        sq_eq_zero_iff.1 (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])⟩
    simp [hv'] at hv

/-- Two squares that touch in a corner are not a surface, and so not the surface of a bordism. -/
theorem PlanarSurfaceBordism.support_ne_squares (W : PlanarSurfaceBordism) :
    W.support ≠ Icc 0 1 ∪ Icc (-1) 0 := by
  intro hW
  have hu : ∀ᶠ t : ℝ in 𝓝 0, (0 : Fin 2 → ℝ) + t • ![1, 1] ∈ W.support := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t ht
    rw [hW, zero_add]
    rcases le_total 0 t with h | h
    · exact .inl (by simp [Pi.le_def, Fin.forall_fin_two, h, ht.2])
    · exact .inr (by simp [Pi.le_def, Fin.forall_fin_two, h, ht.1])
  have hv : ∀ t : ℝ, t ≠ 0 → (0 : Fin 2 → ℝ) + t • ![1, -1] ∉ W.support := by
    intro t ht h
    rw [hW, zero_add] at h
    refine ht ?_
    rcases h with h | h <;> simp [Pi.le_def, Fin.forall_fin_two] at h <;> linarith
  have h0 : (0 : Fin 2 → ℝ) ∈ W.support := by simpa using hu.self_of_nhds
  have hint : (0 : Fin 2 → ℝ) ∉ interior W.support := fun h => by
    have hc : Continuous fun t : ℝ => (0 : Fin 2 → ℝ) + t • ![1, -1] := by fun_prop
    have h1 := (hc.tendsto 0).eventually
      (by simpa using mem_interior_iff_mem_nhds.1 h : ∀ᶠ q in 𝓝 _, q ∈ W.support)
    obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact hv t (ne_of_gt ht0) ht
  have hsm : ∀ A, (0 : Fin 2 → ℝ) ∈ A → ¬ IsSmoothBoundaryAt W.support A 0 := by
    rintro A hA ⟨h, hd, hne, hev⟩
    have h00 : h 0 = 0 := hev.self_of_nhds.2.1 hA
    have hd' : ∀ v, HasDerivAt (fun t : ℝ => h (0 + t • v)) (fderiv ℝ h 0 v) 0 := fun v =>
      (hd.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    have hl : ∀ v : Fin 2 → ℝ, Tendsto (fun t : ℝ => 0 + t • v) (𝓝 0) (𝓝 0) := fun v => by
      have hc : Continuous fun t : ℝ => 0 + t • v := by fun_prop
      simpa using hc.tendsto 0
    have h1 : fderiv ℝ h 0 ![1, 1] = 0 := by
      refine IsLocalMin.hasDerivAt_eq_zero (f := fun t : ℝ => h (0 + t • ![1, 1])) ?_ (hd' _)
      filter_upwards [hu, (hl ![1, 1]).eventually hev] with t ht ht'
      simpa [h00] using ht'.1.1 ht
    have h2 : fderiv ℝ h 0 ![1, -1] = 0 := by
      refine IsLocalMax.hasDerivAt_eq_zero (f := fun t : ℝ => h (0 + t • ![1, -1])) ?_ (hd' _)
      filter_upwards [(hl ![1, -1]).eventually hev] with t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · simpa [h00] using (not_le.1 (mt ht.1.2 (hv t ht0))).le
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have hv' : v = ((v 0 + v 1) / 2) • ![1, 1] + ((v 0 - v 1) / 2) • ![1, -1] :=
      funext <| Fin.forall_fin_two.2 ⟨by simp; ring, by simp; ring⟩
    rw [hv', map_add, map_smul, map_smul, h1, h2]
    simp
  have hf : (0 : Fin 2 → ℝ) ∈ W.incoming ∪ W.outgoing :=
    W.frontier_support ▸ ⟨subset_closure h0, hint⟩
  by_cases h1 : (0 : Fin 2 → ℝ) ∈ W.incoming
  · by_cases h2 : (0 : Fin 2 → ℝ) ∈ W.outgoing
    · obtain ⟨e, f, g, -, -, hf0, hg0, -, -, -, hev⟩ := W.isCuspAt 0 ⟨h1, h2⟩
      have hl : Tendsto (fun t : ℝ => t • e.symm ![1, 1]) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun t : ℝ => t • e.symm ![1, 1] := by fun_prop
        simpa using hc.tendsto 0
      have hW' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t * (e.symm ![1, 1]).1 ∧
          t * (e.symm ![1, 1]).2 ∈
            Icc (f (t * (e.symm ![1, 1]).1)) (g (t * (e.symm ![1, 1]).1)) := by
        filter_upwards [hu, hl.eventually hev] with t ht ht'
        exact ht'.1.1 (by simpa using ht)
      obtain ⟨t, ht, ht0⟩ := ((hW'.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      obtain ⟨s, hs, hs0⟩ := ((hW'.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      have ht0 : 0 < t := ht0
      have hs0 : s < 0 := hs0
      have hx : (e.symm ![1, 1]).1 = 0 := le_antisymm
        (nonpos_of_mul_nonneg_right hs.1 hs0) (nonneg_of_mul_nonneg_right ht.1 ht0)
      have hy : (e.symm ![1, 1]).2 = 0 := by
        have := ht.2
        rw [hx, mul_zero, hf0, hg0, Icc_self, mem_singleton_iff] at this
        exact (mul_eq_zero.1 this).resolve_left ht0.ne'
      have := e.symm.injective ((Prod.ext hx hy : e.symm ![1, 1] = 0).trans (map_zero _).symm)
      simpa using congrFun this 0
    · exact hsm _ h1 (W.isSmoothBoundaryAt_incoming 0 ⟨h1, h2⟩)
  · have h2 := hf.resolve_left h1
    exact hsm _ h2 (W.isSmoothBoundaryAt_outgoing 0 ⟨h2, h1⟩)

/-- A planar surface bordism `∅ → ∅` is empty: with no boundary a compact region of the plane is
clopen, hence empty. Fails if the frontier of the region is not pinned to its boundary.
Catalogue: qt-con-the-bordism-u1. -/
theorem PlanarSurfaceBordism.support_eq_empty (W : PlanarSurfaceBordism)
    (hi : W.incoming = ∅) (ho : W.outgoing = ∅) : W.support = ∅ := by
  have hc : IsClopen W.support :=
    isClopen_iff_frontier_eq_empty.2 (by rw [W.frontier_support, hi, ho, union_empty])
  rcases isClopen_iff.1 hc with h | h
  · exact h
  · exact absurd (h ▸ W.isCompact_support) (noncompact_univ _)

/-- A planar surface bordism is a surface, not a point: no planar surface bordism has support the
single point `{0}` (whose interior is empty). Fails if the carrier admits degenerate supports (a
point, a segment, a circle), i.e. if the region is not the closure of its interior.
Catalogue: qt-con-the-bordism-u1. -/
theorem PlanarSurfaceBordism.support_ne_singleton_zero (W : PlanarSurfaceBordism) :
    W.support ≠ {0} := by
  intro h
  have h' := W.closure_interior_support
  rw [h, interior_singleton, closure_empty] at h'
  exact (singleton_ne_empty (0 : Fin 2 → ℝ)) h'.symm

/-- `u1 : ∅ → S¹` has empty source: the whole frontier of the disc (the unit circle) is outgoing.
Fails if `u1` is read as `S¹ → ∅`, the circle incoming.
Catalogue: qt-con-the-bordism-u1. -/
theorem frontier_disc : frontier disc.support = disc.outgoing := by
  rw [disc.frontier_support]; exact empty_union _

/-- `u1` is a disc, not its boundary circle: the origin is an interior point. Fails if the bulk of
`u1` is dropped.
Catalogue: qt-con-the-bordism-u1. -/
theorem zero_mem_interior_disc : (0 : Fin 2 → ℝ) ∈ interior disc.support := by
  refine interior_maximal (t := {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 < 1})
    (fun p hp => le_of_lt (show p 0 ^ 2 + p 1 ^ 2 < 1 from hp))
    (isOpen_lt (by fun_prop) continuous_const) ?_
  show (0 : Fin 2 → ℝ) 0 ^ 2 + (0 : Fin 2 → ℝ) 1 ^ 2 < 1
  norm_num

/-- The genuine planar surface bordism of the source: `u1 : ∅ → S¹`, the closed unit disc with the
unit circle outgoing (Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Example 1.1.6,
pdf p. 25). Its support has nonempty interior (`zero_mem_interior_disc`).
Catalogue: qt-con-the-bordism-u1. -/
def unitDiscBordism : PlanarSurfaceBordism := disc

/-- The model `unitDiscBordism` is not the empty bordism: the origin lies in its support. -/
theorem zero_mem_unitDiscBordism_support : (0 : Fin 2 → ℝ) ∈ unitDiscBordism.support :=
  interior_subset zero_mem_interior_disc

/-- The corners of `v1`, where its source (cap and cup) meets its target (the two intervals), are
`(0, ±1)`, `(1, ±1)`. Fails if the cap and cup do not end at the ends of the intervals.
Catalogue: qt-con-the-bordism-v1. -/
theorem cuspedStrip_corners : cuspedStrip.incoming ∩ cuspedStrip.outgoing =
    {![0, -1], ![0, 1], ![1, -1], ![1, 1]} := by
  ext p
  have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  simp only [cuspedStrip, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, hy⟩, hx, -⟩
    have hy' : |p 1| = 1 := by rcases hx with h | h <;> simpa [h] using hy
    rcases hx with hx | hx <;> rcases eq_or_eq_neg_of_abs_eq hy' with hy | hy <;>
      rw [hp, hx, hy] <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-- The cup of `v1` belongs to its source: its lowest point `(1/2, 1/2)` is incoming. Fails if the
source and target of `v1` are exchanged, or if the cap and cup are flat (right-angled corners).
Catalogue: qt-con-the-bordism-v1. -/
theorem cuspedStrip_cup_mem_incoming : ![1 / 2, 1 / 2] ∈ cuspedStrip.incoming := by
  have h : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 1 / 2; norm_num
  · show (1 / 2 : ℝ) ≤ 1; norm_num
  · show |(1 / 2 : ℝ)| = 1 - √((1 / 2 : ℝ) * (1 - 1 / 2))
    rw [h, abs_of_pos (by norm_num)]
    norm_num

/-- `v1` has cusps, not right-angled corners: near the corner `(0, -1)`, the point `(1/4, -3/4)`
of the square `[0,1] × [-1,1]` lies below the cap, outside `v1`. Fails if the corners are right
angles (the region the square).
Catalogue: qt-con-the-bordism-v1. -/
theorem cuspedStrip_not_mem_square : ![1 / 4, -3 / 4] ∉ cuspedStrip.support := by
  intro h
  have h2 : |(-3 / 4 : ℝ)| ≤ 1 - √((1 / 4 : ℝ) * (1 - 1 / 4)) := h.2
  have hs : (1 / 4 : ℝ) < √((1 / 4 : ℝ) * (1 - 1 / 4)) := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [abs_of_neg (by norm_num)] at h2
  linarith

/-- `S : pt₊ → pt₊`: its incoming end and its outgoing end are both `pt₊`. Fails if `S` has the
ends of `ev` or of a coevaluation, or runs from `pt₋` to `pt₋`.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem loopBordism_source_target :
    Nonempty (loopBordism.sourcePoints.Iso OrthoFramedPoints.posPoint) ∧
      Nonempty (loopBordism.targetPoints.Iso OrthoFramedPoints.posPoint) :=
  ⟨⟨⟨startEnd, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath (-1) 0; rw [rotationPath_start]
    · exact absurd h (by decide)⟩⟩,
   ⟨⟨finishEnd, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · exact absurd h (by decide)
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath (-1) 1; rw [rotationPath_end]⟩⟩⟩

/-- A quarter of the way along, the framing of `S` has made a quarter turn clockwise: the entry
`(1, 0)` of its rotation matrix is `sin(-π/2) = -1`. Fails if `S` turns counterclockwise (is `S⁻¹`),
does not turn, or turns twice.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem loopBordism_frame_quarter :
    ((loopBordism.frame () quarterTime : orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -1 := by
  have e : 2 * π * ((-1 : ℤ) : ℝ) * ((quarterTime : I) : ℝ) = -(π / 2) := by
    simp only [quarterTime]; push_cast; ring
  show rotationMatrix (2 * π * ((-1 : ℤ) : ℝ) * ((quarterTime : I) : ℝ)) 1 0 = -1
  rw [e]; norm_num [rotationMatrix]

/-- `S` turns as `ev^R` does, traversed backwards: at `s` its framing is that of `ev^R` at `1 - s`
with the tangent line turned back. Fails if `S` turns counterclockwise (as `ev^L`).
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem loopBordism_frame_eq_evaluationRightAdjoint (s : I) :
    loopBordism.frame () s = evaluationRightAdjoint.frame () (σ s) * reflectLast := by
  show rotationPath (-1) s = _
  rw [evaluationRightAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one, rotationPath_neg,
    neg_neg]

/-- The stabilization at `k = 1` is the inflation of `Bord^fr_2` into `Bord^fr_3`: the new normal
direction first and fixed. Fails if the stabilization moves the new directions or forgets the
framing path.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem stabilize_one_eq_inflate (A : OrthoFramedArcs (Fin 2)) : A.stabilize 1 = A.inflate := rfl

/-- The stabilized loop bordism is a `(k + 2)`-framed bordism `pt₊ → pt₊`: its framing is the
identity of `O(k + 2)` at both ends. Fails if the stabilization reflects the new directions.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem stabilize_loopBordism_ends (k : ℕ) :
    (loopBordism.stabilize k).frame () 0 = 1 ∧ (loopBordism.stabilize k).frame () 1 = 1 := by
  constructor <;> apply Subtype.ext
  · show fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0
      ((rotationPath (-1) 0 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [rotationPath_start]; exact fromBlocks_one
  · show fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0
      ((rotationPath (-1) 1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [rotationPath_end]; exact fromBlocks_one

/-- The stabilized loop bordism still turns: a quarter of the way along, its framing acts on the
old directions `ℝ_{-1} ⊕ T[0,1]` as a clockwise quarter turn. Fails if the stabilization forgets
the framing path.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
theorem stabilize_loopBordism_frame_quarter (k : ℕ) :
    (((loopBordism.stabilize k).frame () quarterTime : orthogonalGroup (Fin k ⊕ Fin 2) ℝ) :
      Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℝ) (.inr 1) (.inr 0) = -1 := by
  show fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0
    ((loopBordism.frame () quarterTime : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    (.inr 1) (.inr 0) = -1
  rw [fromBlocks_apply₂₂]; exact loopBordism_frame_quarter

/-- `S⁻¹ : pt₊ → pt₊`: its incoming end and its outgoing end are both `pt₊`. Fails if `S⁻¹` has
the ends of `ev` or of a coevaluation.
Catalogue: qt-def-the-inverse-loop-bordism-s-1. -/
theorem inverseLoopBordism_source_target :
    Nonempty (inverseLoopBordism.sourcePoints.Iso OrthoFramedPoints.posPoint) ∧
      Nonempty (inverseLoopBordism.targetPoints.Iso OrthoFramedPoints.posPoint) :=
  ⟨⟨⟨startEnd, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath 1 0; rw [rotationPath_start]
    · exact absurd h (by decide)⟩⟩,
   ⟨⟨finishEnd, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · exact absurd h (by decide)
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath 1 1; rw [rotationPath_end]⟩⟩⟩

/-- The framing path of `S⁻¹` is the pointwise inverse of that of `S` (so their concatenation is
null-homotopic rel ends, `S ∘ S⁻¹ ≅ id`). Fails if `S⁻¹` turns as `S` does, or does not turn.
Catalogue: qt-def-the-inverse-loop-bordism-s-1. -/
theorem inverseLoopBordism_mul_loopBordism (s : I) :
    inverseLoopBordism.frame () s * loopBordism.frame () s = 1 := by
  apply Subtype.ext
  show rotationMatrix (2 * π * ((1 : ℤ) : ℝ) * s) * rotationMatrix (2 * π * ((-1 : ℤ) : ℝ) * s) = 1
  have h := sin_sq_add_cos_sq (2 * π * (s : ℝ))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]

/-- A quarter of the way along, the framing of `S⁻¹` has made a quarter turn counterclockwise
(`+1 ∈ ℤ`, counterclockwise positive): the entry `(1, 0)` is `sin(π/2) = 1`. Fails if `S⁻¹` turns
clockwise (is `S`) or does not turn.
Catalogue: qt-def-the-inverse-loop-bordism-s-1. -/
theorem inverseLoopBordism_frame_quarter :
    ((inverseLoopBordism.frame () quarterTime : orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
  have e : 2 * π * ((1 : ℤ) : ℝ) * ((quarterTime : I) : ℝ) = π / 2 := by
    simp only [quarterTime]; push_cast; ring
  show rotationMatrix (2 * π * ((1 : ℤ) : ℝ) * ((quarterTime : I) : ℝ)) 1 0 = 1
  rw [e]; norm_num [rotationMatrix]

/-- `S⁻¹` turns as `ev^L` does, traversed backwards. Fails if `S⁻¹` turns clockwise (as `ev^R`).
Catalogue: qt-def-the-inverse-loop-bordism-s-1. -/
theorem inverseLoopBordism_frame_eq_evaluationLeftAdjoint (s : I) :
    inverseLoopBordism.frame () s = evaluationLeftAdjoint.frame () (σ s) * reflectLast := by
  show rotationPath 1 s = _
  rw [evaluationLeftAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one, rotationPath_neg]

end Bordism

end
