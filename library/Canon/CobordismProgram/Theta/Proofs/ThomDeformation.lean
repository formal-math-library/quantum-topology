import Canon.CobordismProgram.Theta.Proofs.ColumnHomotopy
import Canon.CobordismProgram.Theta.Proofs.NormalTransport

/-!
# Deforming maps to Thom spaces of planes into the stage

A map of a compact space to the Thom space of the normal planes whose values near the zero section
are supported on half of the coordinates deforms into the image of the stage: stretching sends
the vectors of squared length at least one half to the base point, then the values are moved and
carry the vectors along.

## Main results

* `CobordismProgram.Submanifolds.exists_thomDeformation`
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta MadsenTillmann

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square length of a stretched vector. -/
theorem norm_stretch_one_sq {w : E} (h : ‖w‖ < 1) :
    ‖stretch 1 w‖ ^ 2 = ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [stretch, norm_smul, norm_inv, one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]

variable [FiniteDimensional ℝ E] {d : ℕ} {D : FieldKind E}
  {L : C(PlaneValue D d, RealGrassmannian d E)}

/-- A foot cut to the Thom space keeps its value and vector. -/
theorem mem_of_mem_thomKey_cut {o : Option (PlaneValue D d × E)} {a : PlaneValue D d × E}
    (h : a ∈ thomKey L (cut L o)) : a ∈ o := by
  rcases o with _ | a'
  · simp [cut, thomKey_base] at h
  · by_cases h1 : (L a'.1).1 a'.2 = 0 ∧ ‖a'.2‖ ≤ 1
    · simp only [cut, dif_pos h1, thomKey_thomMk] at h
      split_ifs at h with h2
      · exact h
      · simp at h
    · simp [cut, dif_neg h1, thomKey_base] at h

/-- A point without value is the base point. -/
theorem eq_thomBase_of_thomKey_eq_none {x : ThomPlanes L} (h : thomKey L x = none) :
    x = thomBase L := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with q | u
    · by_cases hq : ‖q.1.2‖ < 1
      · have h' : thomKey L (thomMk L q) = none := h
        rw [thomKey_thomMk, if_pos hq] at h'
        cases h'
      · exact thomMk_eq_base L (le_antisymm q.2.2 (not_lt.1 hq))
    · rfl

/-- The stretching keeps the values of the points. -/
theorem fst_of_mem_thomKey_thomHomotopy {x : ThomPlanes L} {t : I} {a : PlaneValue D d × E}
    (h : a ∈ thomKey L (thomHomotopy L x t)) : ∃ a₀ ∈ thomKey L x, a.1 = a₀.1 := by
  have h' := mem_of_mem_thomKey_cut h
  rcases ho : thomKey L x with _ | a₀
  · simp [ho, expandData] at h'
  · refine ⟨a₀, rfl, ?_⟩
    simp only [ho, expandData] at h'
    split_ifs at h'
    · exact (congrArg Prod.fst (Option.some.inj h')).symm
    · simp at h'

/-- The stretching keeps the base point. -/
theorem thomHomotopy_base (t : I) : thomHomotopy L (thomBase L) t = thomBase L := rfl

end Cut

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (N : ℕ)

/-- A map supported on half of the coordinates near the zero section deforms into the image of the
stage, keeping what is there and the base point, over the points of its own values. -/
theorem exists_thomDeformation {M : ℕ} (hN : 2 * M ≤ N) {K : Type} [PseudoMetricSpace K]
    [CompactSpace K] (v : C(K, ThomPlanes (planeMap θ (EuclideanSpace ℝ (Fin N)))))
    (hv : ∀ k, ∀ a ∈ thomKey _ (v k), 2 * ‖a.2‖ ^ 2 ≤ 1 → IsSupported M a.1) :
    ∃ W : C(K × I, ThomPlanes (planeMap θ (EuclideanSpace ℝ (Fin N)))),
      (∀ k, W (k, 0) = v k) ∧ (∀ k, W (k, 1) ∈ range (stageThom θ N)) ∧
      (∀ k, v k ∈ range (stageThom θ N) → ∀ t, W (k, t) ∈ range (stageThom θ N)) ∧
      (∀ k, v k = thomBase _ → ∀ t, W (k, t) = thomBase _) ∧
      ∀ k t, ∀ a ∈ thomKey _ (W (k, t)), ∃ a₀ ∈ thomKey _ (v k),
        valuePoint a.1 = valuePoint a₀.1 := by
  classical
  let L := planeMap θ (EuclideanSpace ℝ (Fin N))
  let r : K → ℝ := fun k ↦ thomRadius L (v k)
  have hr : Continuous r := (continuous_thomRadius L).comp v.continuous
  let K₀ : Set K := {k | 2 * r k ^ 2 ≤ 1}
  have hK₀ : IsClosed K₀ := isClosed_le (continuous_const.mul (hr.pow 2)) continuous_const
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀.isCompact
  have hr1 : ∀ k ∈ K₀, r k < 1 := fun k hk ↦ by
    have h : 2 * r k ^ 2 ≤ 1 := hk
    nlinarith
  obtain ⟨data, hdata, hkey⟩ := exists_thomData L
  let a : K₀ → PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d ×
      EuclideanSpace ℝ (Fin N) := fun k ↦ data ⟨v k.1, hr1 k.1 k.2⟩
  have ha : Continuous a :=
    hdata.comp ((v.continuous.comp continuous_subtype_val).subtype_mk _)
  have hka : ∀ k : K₀, thomKey L (v k.1) = some (a k) := fun k ↦ hkey ⟨v k.1, hr1 k.1 k.2⟩
  have haspec : ∀ k : K₀, (L (a k).1).1 (a k).2 = 0 ∧ ‖(a k).2‖ = r k.1 := fun k ↦
    (thomKey_spec L (v k.1)).2.2 _ (hka k)
  have hsupp : ∀ k : K₀, IsSupported M (a k).1 := fun k ↦
    hv k.1 _ (hka k) ((haspec k).2.symm ▸ k.2)
  obtain ⟨H, hH0, hH1, hHfix, hHpt⟩ := exists_columnHomotopy θ N hN
  let Y : C(K₀ × I, PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) :=
    H.comp ⟨fun z ↦ (⟨(a z.1).1, hsupp z.1⟩, z.2),
      (((continuous_fst.comp (ha.comp continuous_fst))).subtype_mk _).prodMk continuous_snd⟩
  have hY0 : ∀ k, Y (k, 0) = (a k).1 := fun k ↦ hH0 _
  obtain ⟨w, hworth, hwnorm, hw0, hwfix⟩ := exists_normalTransport (L.comp Y)
    ⟨fun k ↦ (a k).2, continuous_snd.comp ha⟩ fun k ↦ by
      show (L (Y (k, 0))).1 (a k).2 = 0
      rw [hY0]
      exact (haspec k).1
  have hlen : ∀ z : K₀ × I, ‖w z‖ = r z.1.1 := fun z ↦ (hwnorm z).trans (haspec z.1).2
  have hwlt : ∀ z : K₀ × I, ‖w z‖ < 1 := fun z ↦ (hlen z).symm ▸ hr1 _ z.1.2
  have hsq : ∀ z : K₀ × I, ‖stretch 1 (w z)‖ ^ 2 = r z.1.1 ^ 2 / (1 - r z.1.1 ^ 2) := fun z ↦ by
    rw [norm_stretch_one_sq (hwlt z), hlen]
  have hden : ∀ z : K₀ × I, 0 < 1 - r z.1.1 ^ 2 := fun z ↦ by
    have : 2 * r z.1.1 ^ 2 ≤ 1 := z.1.2
    linarith
  have hle : ∀ z : K₀ × I, ‖stretch 1 (w z)‖ ≤ 1 := fun z ↦
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
      rw [hsq, div_le_one (hden z)]
      linarith [show 2 * r z.1.1 ^ 2 ≤ 1 from z.1.2])
  -- the transport after stretching
  let q : K₀ × I → NormalDisc L := fun z ↦
    ⟨(Y z, stretch 1 (w z)), by
      show (L (Y z)).1 (stretch 1 (w z)) = 0
      rw [stretch, map_smul, show (L (Y z)).1 (w z) = 0 from hworth z, smul_zero], hle z⟩
  have hq : Continuous q := (Y.continuous.prodMk (continuousOn_stretch.comp_continuous
    (continuous_const.prodMk w.continuous) fun z ↦ by
      show (1 : ℝ) * ‖w z‖ ^ 2 < 1
      rw [one_mul, hlen]
      linarith [hden z])).subtype_mk _
  let f : K × I → ThomPlanes L := fun z ↦
    if h : z.1 ∈ K₀ then thomMk L (q (⟨z.1, h⟩, z.2)) else thomBase L
  have hfin : ∀ (k : K) (h : k ∈ K₀) (t : I), f (k, t) = thomMk L (q (⟨k, h⟩, t)) :=
    fun k h t ↦ by simp only [f, h, dite_true]
  have hfout : ∀ (k : K), k ∉ K₀ → ∀ t : I, f (k, t) = thomBase L :=
    fun k h t ↦ by simp only [f, h, dite_false]
  have hf : Continuous f := by
    have hcov : {z : K × I | 2 * r z.1 ^ 2 ≤ 1} ∪ {z : K × I | 1 ≤ 2 * r z.1 ^ 2} = univ :=
      eq_univ_of_forall fun z : K × I ↦ (mem_union _ _ _).2 (le_total (2 * r z.1 ^ 2) 1)
    rw [← continuousOn_univ, ← hcov]
    have hr2 : Continuous fun z : K × I ↦ 2 * r z.1 ^ 2 :=
      continuous_const.mul ((hr.comp continuous_fst).pow 2)
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hr2 continuous_const)
      (isClosed_le continuous_const hr2)
    · rw [continuousOn_iff_continuous_domRestrict]
      let ι : {z : K × I | 2 * r z.1 ^ 2 ≤ 1} → K₀ × I := fun z ↦ (⟨z.1.1, z.2⟩, z.1.2)
      have hι : Continuous ι := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
      refine ((continuous_thomMk L).comp (hq.comp hι)).congr fun z ↦ ?_
      show thomMk L (q (ι z)) = f z.1
      exact (hfin z.1.1 z.2 z.1.2).symm
    · refine (continuousOn_const (c := thomBase L)).congr fun z hz ↦ ?_
      show f z = thomBase L
      by_cases h : z.1 ∈ K₀
      · refine (hfin z.1 h z.2).trans (thomMk_eq_base L ?_)
        have h2 : 2 * r z.1 ^ 2 = 1 := le_antisymm h hz
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
        show ‖stretch 1 (w (⟨z.1, h⟩, z.2))‖ ^ 2 = 1
        rw [hsq, div_eq_one_iff_eq (hden (⟨z.1, h⟩, z.2)).ne']
        linarith
      · exact hfout z.1 h z.2
  -- it starts at the end of the stretching
  have hf0 : ∀ k, f (k, 0) = thomHomotopy L (v k) 1 := fun k ↦ by
    by_cases h : k ∈ K₀
    · refine (hfin k h 0).trans ?_
      have hlt : ((1 : I) : ℝ) * ‖(a ⟨k, h⟩).2‖ ^ 2 < 1 := by
        rw [Icc.coe_one, one_mul, (haspec ⟨k, h⟩).2]
        linarith [hden (⟨k, h⟩, (0 : I))]
      have he : thomHomotopy L (v k) 1 = cut L (some ((a ⟨k, h⟩).1, stretch 1 (a ⟨k, h⟩).2)) := by
        rw [thomHomotopy, hka ⟨k, h⟩, expandData, if_pos hlt]
        rfl
      have hq0 : (q (⟨k, h⟩, 0)).1 = ((a ⟨k, h⟩).1, stretch 1 (a ⟨k, h⟩).2) := by
        show (Y (⟨k, h⟩, 0), stretch 1 (w (⟨k, h⟩, 0))) = _
        rw [hY0, hw0]
        rfl
      rw [he, ← hq0, cut, dif_pos (q (⟨k, h⟩, 0)).2]
    · refine (hfout k h 0).trans ?_
      rcases ho : thomKey L (v k) with _ | a₀
      · rw [eq_thomBase_of_thomKey_eq_none ho, thomHomotopy_base]
      · have hn : ‖a₀.2‖ = r k := ((thomKey_spec L (v k)).2.2 _ ho).2
        have hlt1 : ‖a₀.2‖ < 1 := hn ▸ (thomKey_spec L (v k)).1.2 (by rw [ho]; rfl)
        have hlt : ((1 : I) : ℝ) * ‖a₀.2‖ ^ 2 < 1 := by
          rw [Icc.coe_one, one_mul]
          nlinarith [norm_nonneg a₀.2]
        rw [thomHomotopy, ho, expandData, if_pos hlt, cut]
        rw [dif_neg]
        intro h1
        refine h ?_
        have hd : 0 < 1 - ‖a₀.2‖ ^ 2 := by nlinarith [norm_nonneg a₀.2]
        have h2 : ‖stretch 1 a₀.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.2
        rw [norm_stretch_one_sq hlt1, div_le_one hd, hn] at h2
        show 2 * r k ^ 2 ≤ 1
        linarith
  let P : ContinuousMap.Homotopy v
      ⟨fun k ↦ f (k, 0), hf.comp (continuous_id.prodMk continuous_const)⟩ :=
    { toFun := fun z ↦ thomHomotopy L (v z.2) z.1
      continuous_toFun := continuous_thomHomotopy.comp
        ((v.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun k ↦ thomHomotopy_zero _
      map_one_left := fun k ↦ (hf0 k).symm }
  let Q : ContinuousMap.Homotopy
      (⟨fun k ↦ f (k, 0), hf.comp (continuous_id.prodMk continuous_const)⟩ :
      C(K, ThomPlanes L)) ⟨fun k ↦ f (k, 1), hf.comp (continuous_id.prodMk continuous_const)⟩ :=
    { toFun := fun z ↦ f (z.2, z.1)
      continuous_toFun := hf.comp continuous_swap
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have hrange : ∀ k, v k ∈ range (stageThom θ N) → ∀ t,
      f (k, t) ∈ range (stageThom θ N) := fun k hk t ↦ by
    by_cases h : k ∈ K₀
    · have hs : IsStageValue θ N (a ⟨k, h⟩).1 := mem_range_stageThom.1 hk _ (hka ⟨k, h⟩)
      rw [show f (k, t) = thomMk L (q (⟨k, h⟩, t)) from hfin k h _, mem_range_stageThom]
      intro b hb
      rw [thomKey_thomMk] at hb
      split_ifs at hb
      · rw [← Option.some.inj hb]
        show IsStageValue θ N (Y (⟨k, h⟩, t))
        rw [show Y (⟨k, h⟩, t) = (a ⟨k, h⟩).1 from hHfix ⟨(a ⟨k, h⟩).1, _⟩ hs t]
        exact hs
      · simp at hb
    · rw [show f (k, t) = thomBase L from hfout k h _]
      exact ⟨ThomSpace.base θ N, rfl⟩
  have hbase : ∀ k, v k = thomBase L → ∀ t, f (k, t) = thomBase L := fun k hk t ↦
    hfout k (fun h ↦ by
      have h1 : r k < 1 := hr1 k h
      rw [show r k = 1 from (congrArg (thomRadius L) hk).trans rfl] at h1
      exact lt_irrefl _ h1) t
  refine ⟨⟨fun z ↦ (P.trans Q) (z.2, z.1), (P.trans Q).continuous.comp continuous_swap⟩,
    fun k ↦ (P.trans Q).apply_zero k, fun k ↦ ?_, fun k hk t ↦ ?_, fun k hk t ↦ ?_,
    fun k t b hb ↦ ?_⟩
  · show (P.trans Q) (1, k) ∈ range (stageThom θ N)
    rw [(P.trans Q).apply_one]
    show f (k, 1) ∈ range (stageThom θ N)
    by_cases h : k ∈ K₀
    · rw [show f (k, 1) = thomMk L (q (⟨k, h⟩, 1)) from hfin k h _, mem_range_stageThom]
      intro b hb
      rw [thomKey_thomMk] at hb
      split_ifs at hb
      · rw [← Option.some.inj hb]
        exact hH1 _
      · simp at hb
    · rw [show f (k, 1) = thomBase L from hfout k h _]
      exact ⟨ThomSpace.base θ N, rfl⟩
  · show (P.trans Q) (t, k) ∈ range (stageThom θ N)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · refine mem_range_stageThom.2 fun b hb ↦ ?_
      obtain ⟨a₀, ha₀, he⟩ := fst_of_mem_thomKey_thomHomotopy hb
      exact he ▸ mem_range_stageThom.1 hk a₀ ha₀
    · exact hrange k hk _
  · show (P.trans Q) (t, k) = thomBase L
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · show thomHomotopy L (v k) _ = _
      rw [hk]
      exact thomHomotopy_base _
    · exact hbase k hk _
  · change b ∈ thomKey L ((P.trans Q) (t, k)) at hb
    rw [ContinuousMap.Homotopy.trans_apply] at hb
    split_ifs at hb
    · obtain ⟨a₀, ha₀, he⟩ := fst_of_mem_thomKey_thomHomotopy hb
      exact ⟨a₀, ha₀, congrArg valuePoint he⟩
    · change b ∈ thomKey L (f (k, _)) at hb
      by_cases h : k ∈ K₀
      · rw [hfin k h _, thomKey_thomMk] at hb
        split_ifs at hb
        · refine ⟨a ⟨k, h⟩, hka ⟨k, h⟩, ?_⟩
          rw [← Option.some.inj hb]
          exact hHpt _
        · simp at hb
      · rw [hfout k h _, thomKey_base] at hb
        simp at hb

end CobordismProgram.Submanifolds
