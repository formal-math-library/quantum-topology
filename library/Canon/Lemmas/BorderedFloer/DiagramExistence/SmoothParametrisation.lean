/-
Parametrisations of surfaces by a pointed matched circle made regular on the disc and the cores.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PlaneSmoothing
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts

/-!
# Regular parametrisations

A homeomorphism from the surface of a pointed matched circle to a smooth surface becomes, after
an isotopy of the target, regular in the coordinate of the polygon on the closed disc of radius
three quarters and in the coordinates of the strips along the cores of the handles.

## Main results

* `BorderedFloer.PointedMatchedCircle.exists_isotopy_regular`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- Seen from the partner a strip is turned by a half turn. -/
theorem sideMap_partner (p : Fin (4 * k)) {w : ℂ} (hw : w ∈ sideBox k) :
    Z.sideMap (Z.partner p) w = Z.sideMap p (-w) := by
  have hn : -w ∈ sideBox k := by simpa [sideBox] using hw
  have hl := Z.sideEmb_eq_or (Z.partner p) ⟨w, hw⟩
  have hr := Z.sideEmb_eq_or p ⟨-w, hn⟩
  rw [Z.partner_partner] at hl
  rcases le_total w.re 0 with h | h
  · exact (hl.1 h).trans (((hr.2 (by simpa using h)).trans (by rw [neg_neg])).symm)
  · exact (hl.2 h).trans (hr.1 (by simpa using h)).symm

theorem isOpen_sideBox (k : ℕ) : IsOpen (sideBox k) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem isLocalDiffeomorphAt_sectorPoint (p : Fin (4 * k)) (w : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sectorPoint p) w := by
  have hs : ContDiff ℝ ∞ (sectorPoint p) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_id.add contDiff_const)
  refine Port.isLocalDiffeomorphAt_of_isRegularAt isOpen_univ
    (fun z _ => ⟨hs.contDiffAt, ?_⟩) (mem_univ w)
  have hd : HasDerivAt (sectorPoint p) (sectorPoint p z) z := by
    simpa using! ((hasDerivAt_id z).add_const _).cexp
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  have h0 : sectorPoint p z ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun a b h => by simpa [h0] using h, fun a => ⟨a / sectorPoint p z, ?_⟩⟩
  simp [h0]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Regularity in the polygon gives regularity in a strip off its axis. -/
theorem isLocalDiffeomorphAt_sideMap {f : Z.Surface → X} (p : Fin (4 * k)) {w : ℂ}
    (hw : w.re ≤ Real.log (3 / 4) ∨ -Real.log (3 / 4) ≤ w.re)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => f (Z.planePoint z)) z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => f (Z.sideMap p w)) w := by
  have hc : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hexp : ∀ {r : ℝ}, r ≤ Real.log (3 / 4) → Real.exp r ≤ 3 / 4 := fun h =>
    (Real.exp_le_exp.2 h).trans_eq (Real.exp_log (by norm_num))
  rcases hw with h | h
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_sectorPoint p w).comp (K := 𝓡 2) (P := X)
        (hf _ (by rw [norm_sectorPoint]; exact hexp h))) ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show w.re < 0 by linarith)] with v hv
    show f _ = f _
    rw [sideMap, if_pos (le_of_lt hv)]
  · have hneg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => -v) w :=
      (ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph w
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hneg.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
        (isLocalDiffeomorphAt_sectorPoint (Z.partner p) (-w))).comp (K := 𝓡 2) (P := X)
        (hf _ (by
          show ‖sectorPoint (Z.partner p) (-w)‖ ≤ _
          rw [norm_sectorPoint, Complex.neg_re]; exact hexp (by linarith)))) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 0 < w.re by linarith)] with v hv
    show f _ = f _
    rw [sideMap, if_neg (not_le.2 hv)]
    rfl

omit [IsManifold (𝓡 2) ∞ X] in
/-- The motions of the surface of one strip keep the regularity in the polygon. -/
theorem isLocalDiffeomorphAt_planePoint (ψ : Z.Surface ≃ₜ X) (p : Fin (4 * k)) (G : X ≃ₜ X)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ sideBox k)
    (hG : ∀ x ∉ (fun w => ψ (Z.sideMap p w)) '' Q, G x = x)
    (hψ : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z)
    (hGd : ∀ w ∈ sideBox k ∩ {w | w.re ≤ Real.log (3 / 4) ∨ -Real.log (3 / 4) ≤ w.re},
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => G (ψ (Z.sideMap p w))) w)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => G (ψ (Z.planePoint z))) z := by
  have hcont : ContinuousOn (fun w => ψ (Z.sideMap p w)) (sideBox k) :=
    ψ.continuous.comp_continuousOn (continuousOn_iff_continuous_domRestrict.2
      (Z.continuous_sideEmb p))
  by_cases hm : ψ (Z.planePoint z) ∈ (fun w => ψ (Z.sideMap p w)) '' Q
  · obtain ⟨w, hwQ, he⟩ := hm
    have hw := hQU hwQ
    have he' : Z.sideMap p w = Z.planePoint z := ψ.injective he
    have hl := Z.sideEmb_eq_or p ⟨w, hw⟩
    have h34 : ∀ {r : ℝ}, Real.exp r ≤ 3 / 4 → r ≤ Real.log (3 / 4) := fun h =>
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)
    rcases le_or_gt w.re 0 with h | h
    · have hz' : z = sectorPoint p w := Z.eq_of_planePoint_eq (by linarith)
        (by rw [norm_sectorPoint]; exact Real.exp_le_one_iff.2 h) (he'.symm.trans (hl.1 h))
      rw [hz', norm_sectorPoint] at hz
      have hc : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
      rw [hz']
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_sectorPoint p w)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hGd w ⟨hw, .inl (h34 hz)⟩) ?_)
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show w.re < 0 from (h34 hz).trans_lt hc)] with v hv
      show G _ = G _
      rw [sideMap, if_pos (le_of_lt hv)]
    · have hz' : z = sectorPoint (Z.partner p) (-w) := Z.eq_of_planePoint_eq (by linarith)
        (by rw [norm_sectorPoint, Complex.neg_re]; exact Real.exp_le_one_iff.2 (by linarith))
        (he'.symm.trans (hl.2 h.le))
      rw [hz', norm_sectorPoint, Complex.neg_re] at hz
      have hneg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => -v) w :=
        (ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph w
      rw [hz']
      refine Manifold.isLocalDiffeomorphAt_of_comp_right
        (j := fun v => sectorPoint (Z.partner p) (-v)) (w := w)
        (hneg.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
          (isLocalDiffeomorphAt_sectorPoint (Z.partner p) (-w)))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hGd w ⟨hw, .inr (by linarith [h34 hz])⟩) ?_)
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with v hv
      show G _ = G _
      rw [sideMap, if_neg (not_le.2 hv)]
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hψ z hz) ?_
    filter_upwards [(hψ z hz).contMDiffAt.continuousAt.preimage_mem_nhds
      ((hQ.image_of_continuousOn (hcont.mono hQU)).isClosed.isOpen_compl.mem_nhds hm)] with v hv
    exact (hG _ hv).symm

/-- A homeomorphism of the surface of a pointed matched circle onto a smooth surface is made
regular on the closed disc of radius three quarters and along the cores by an isotopy. -/
theorem exists_isotopy_regular (ψ : Z.Surface ≃ₜ X) :
    ∃ H : I → X ≃ₜ X, Continuous (fun p : I × X => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => H 1 (ψ (Z.planePoint z))) z) ∧
      ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => H 1 (ψ (Z.sideMap p w))) s := by
  classical
  suffices h : ∀ S : Finset (Fin (2 * k)), ∃ H : I → X ≃ₜ X,
      Continuous (fun p : I × X => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3 / 4 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => H 1 (ψ (Z.planePoint z))) z) ∧
      ∀ p, Z.matching p ∈ S → ∀ s : ℝ, |s| ≤ Real.log 2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun w => H 1 (ψ (Z.sideMap p w))) s by
    obtain ⟨H, hH, hH0, hd, hs⟩ := h Finset.univ
    exact ⟨H, hH, hH0, hd, fun p => hs p (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨H, Q, hH, hH0, -, -, -, hd⟩ := exists_isotopy_localDiffeomorphAt
      (f := fun z => ψ (Z.planePoint z)) Metric.isOpen_ball
      (ψ.isOpenEmbedding.comp Z.isOpenEmbedding_discEmb) isClosed_empty
      (fun z hz => hz.2.elim) (isCompact_closedBall (0 : ℂ) (3 / 4))
      (Metric.closedBall_subset_ball (by norm_num))
    exact ⟨H, hH, hH0, fun z hz => hd z (.inr (mem_closedBall_zero_iff.2 hz)),
      fun p hp => absurd hp (Finset.notMem_empty _)⟩
  | insert i S hiS ih =>
    obtain ⟨H, hH, hH0, hd, hs⟩ := ih
    by_cases hi : ∃ p, Z.matching p = i
    swap
    · exact ⟨H, hH, hH0, hd, fun p hp =>
        hs p ((Finset.mem_insert.1 hp).resolve_left fun e => hi ⟨p, e⟩)⟩
    obtain ⟨p, hp⟩ := hi
    have hbox : ∀ (q : Fin (4 * k)) {s : ℝ}, |s| ≤ Real.log 2 → (s : ℂ) ∈ sideBox k :=
      fun q _ h => ofReal_mem_sideBox q h
    let ψ' := ψ.trans (H 1)
    obtain ⟨G, Q, hG, hG0, hQ, hQU, hGQ, hGd⟩ := exists_isotopy_localDiffeomorphAt
      (f := fun w => ψ' (Z.sideMap p w)) (isOpen_sideBox k)
      (ψ'.isOpenEmbedding.comp (Z.isOpenEmbedding_sideEmb p))
      ((isClosed_le Complex.continuous_re continuous_const).union
        (isClosed_le continuous_const Complex.continuous_re))
      (fun w hw => Z.isLocalDiffeomorphAt_sideMap (f := ψ') p hw.2 hd)
      (((isCompact_Icc (a := -Real.log 2) (b := Real.log 2))).image Complex.continuous_ofReal)
      (image_subset_iff.2 fun s hs => hbox p (abs_le.2 hs))
    refine ⟨fun s => (H s).trans (G s), hG.comp (continuous_fst.prodMk hH),
      fun x => by simp [hH0, hG0], fun z hz => Z.isLocalDiffeomorphAt_planePoint ψ' p (G 1) hQ hQU
        (hGQ 1) hd (fun w hw => hGd w (.inl hw)) hz, fun q hq s hsq => ?_⟩
    by_cases hqi : Z.matching q = i
    · rcases Z.eq_or_eq_partner (hqi.trans hp.symm) with rfl | rfl
      · exact hGd s (.inr ⟨s, abs_le.1 hsq, rfl⟩)
      · have hneg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => -v) (s : ℂ) :=
          (ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph _
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hneg.comp (K := 𝓡 2) (P := X) (hGd (-(s : ℂ))
            (.inr ⟨-s, abs_le.1 (by rwa [abs_neg]), by simp⟩))) ?_
        filter_upwards [(isOpen_sideBox k).mem_nhds (hbox p hsq)] with v hv
        show G 1 (ψ' _) = G 1 (H 1 (ψ _))
        rw [Z.sideMap_partner p hv]
        rfl
    · have hd' := hs q ((Finset.mem_insert.1 hq).resolve_left hqi) s hsq
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd' ?_
      filter_upwards [(isOpen_sideBox k).mem_nhds (hbox q hsq)] with v hv
      refine (hGQ 1 _ fun ⟨w, hw, he⟩ => ?_).symm
      exact disjoint_left.1 (Z.disjoint_range_sideEmb (p := p) (q := q) (hp ▸ Ne.symm hqi))
        ⟨⟨w, hQU hw⟩, rfl⟩ ⟨⟨v, hv⟩, (ψ'.injective he).symm⟩

end BorderedFloer.PointedMatchedCircle
