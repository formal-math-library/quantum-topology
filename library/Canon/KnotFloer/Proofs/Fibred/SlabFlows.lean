/-
Flows by which parts of a cut piece slide towards its germ.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence

/-!
# Three flows next to a sheet

Near the sutures a flow lowers the suture function and keeps the height; near `R₋` one lowers the
height and keeps the sign of the suture function; near the sheet one lowers the imaginary part of
the sheet map, also past zero, and keeps small heights and small values of the suture function.
Each keeps the value of the sheet map where the others need it, so none carries a point onto the
sheet.  All statements hold for every time up to the natural bound, as the orbits cannot leave the
domains.

## Main results

* `FarFloer.FibredDetection.exists_sutureFlow`
* `FarFloer.FibredDetection.exists_heightFlow`
* `FarFloer.FibredDetection.exists_collarFlow`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- A path that stays in the closed set `B` up to a time while it stays in the open set `V ⊇ B`
stays in `B`. -/
theorem forall_mem_of_bootstrap {X : Type*} [TopologicalSpace X] {B V : Set X} (hB : IsClosed B)
    (hV : IsOpen V) (hBV : B ⊆ V) {γ : ℝ → X} (hγ : Continuous γ) {T : ℝ} (h0 : γ 0 ∈ B)
    (h : ∀ r ∈ Icc 0 T, (∀ q ∈ Icc 0 r, γ q ∈ V) → γ r ∈ B) : ∀ r ∈ Icc 0 T, γ r ∈ B := by
  intro r hr
  set s : Set ℝ := {r | ∀ q ∈ Icc 0 r, γ q ∈ B}
  suffices hs : Icc 0 T ⊆ s from hs hr r (right_mem_Icc.2 hr.1)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
  · refine isClosed_iff_clusterPt.2 fun x hx => ?_
    have hmem : x ∈ closure (s ∩ Icc 0 T) := mem_closure_iff_clusterPt.2 hx
    have hx0 : x ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc hmem
    refine ⟨fun q hq => ?_, hx0⟩
    have hlt : ∀ p ∈ Ico (0 : ℝ) x, γ p ∈ B := fun p hp => by
      obtain ⟨y, hy, hys⟩ := mem_closure_iff.1 hmem (Ioi p) isOpen_Ioi hp.2
      exact hys.1 p ⟨hp.1, le_of_lt hy⟩
    rcases hq.2.eq_or_lt with rfl | hqx
    · rcases hx0.1.eq_or_lt with h' | h'
      · rwa [← h']
      · refine (hB.preimage hγ).closure_subset_iff.2 hlt ?_
        rw [closure_Ico h'.ne]
        exact right_mem_Icc.2 hx0.1
    · exact hlt q ⟨hq.1, hqx⟩
  · intro q hq
    rwa [le_antisymm hq.2 hq.1]
  · rintro x ⟨hx, hxI⟩
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
      ((hV.preimage hγ).mem_nhds (hBV (hx x (right_mem_Icc.2 hxI.1))))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right x he) hxI.2)] with y hy q hq
    rcases le_or_gt q x with hqx | hqx
    · exact hx q ⟨hq.1, hqx⟩
    refine h q ⟨hq.1, hq.2.trans (hy.2.le.trans (min_le_right _ _))⟩ fun p hp => ?_
    rcases le_or_gt p x with hpx | hpx
    · exact hBV (hx p ⟨hp.1, hpx⟩)
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hpx)]
      linarith [hp.2, hq.2, hy.2, min_le_left (x + e) T]

/-- A function on an interval that is constant next to each time at which it has a given value is
constant, when it has that value once. -/
theorem eq_of_locally_eq {α : Type*} [TopologicalSpace α] [T2Space α] {f : ℝ → α}
    (hf : Continuous f) {T q : ℝ} (hq : q ∈ Icc 0 T)
    (h : ∀ r ∈ Icc 0 T, f r = f q → ∀ᶠ r' in 𝓝[Icc 0 T] r, f r' = f r) :
    ∀ r ∈ Icc 0 T, f r = f q := by
  have : PreconnectedSpace (Icc (0 : ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hS : IsClopen {r : Icc (0 : ℝ) T | f r = f q} := by
    refine ⟨isClosed_eq (hf.comp continuous_subtype_val) continuous_const, ?_⟩
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    refine Filter.mem_of_superset (preimage_coe_mem_nhds_subtype.2 (h r r.2 hr)) fun r' hr' => ?_
    exact (show f r' = f r from hr').trans hr
  intro r hr
  exact (hS.eq_univ ⟨⟨q, hq⟩, rfl⟩).ge (mem_univ (⟨r, hr⟩ : Icc (0 : ℝ) T))

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The times next to one at which the orbit is in an open set. -/
private theorem exists_uIcc_subset {γ : ℝ → N} (hγ : Continuous γ) {O : Set N} (hO : IsOpen O)
    {r T : ℝ} (hr : r ∈ Icc 0 T) (h : γ r ∈ O) :
    ∀ᶠ r' in 𝓝[Icc 0 T] r, ∀ p ∈ uIcc r r', γ p ∈ O ∧ p ∈ Icc 0 T := by
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 ((hO.preimage hγ).mem_nhds h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r he), self_mem_nhdsWithin]
    with r' hr' hr'I p hp
  exact ⟨hball (lt_of_le_of_lt (by simpa [Real.dist_eq] using abs_sub_left_of_mem_uIcc hp)
    (by simpa [Real.dist_eq] using hr')), uIcc_subset_Icc hr hr'I hp⟩

/-- Where the rate of a function vanishes along an orbit the function is constant there. -/
theorem eventually_flow_eq (hΦ : IsFlowOf Φ X) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : N} {r T : ℝ} (hr : r ∈ Icc 0 T) {O : Set N}
    (hO : IsOpen O) (hrO : Φ r x ∈ O)
    (hX : ∀ p ∈ Icc 0 T, Φ p x ∈ O → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Φ p x) (X (Φ p x)) = (0 : ℝ)) :
    ∀ᶠ r' in 𝓝[Icc 0 T] r, f (Φ r' x) = f (Φ r x) := by
  have hγ : Continuous fun p => Φ p x :=
    hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [exists_uIcc_subset hγ hO hr hrO] with r' hr'
  rw [show r' = (r' - r) + r by ring, hΦ.map_add,
    hΦ.apply_eq_add_mul hf (c := 0) fun p hp => ?_, zero_mul, add_zero]
  rw [← hΦ.map_add]
  have hp' : p + r ∈ uIcc r r' := by
    rcases le_total 0 (r' - r) with h | h
    · rw [uIcc_of_le h] at hp
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · rw [uIcc_of_ge h] at hp
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  exact hX _ (hr' _ hp').2 (hr' _ hp').1

/-- A function that stands still along an orbit where it is less than `δ` in absolute value
either stands still or stays at least `δ` away from zero on one side. -/
theorem flow_eq_or_le (hΦ : IsFlowOf Φ X) {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {δ : ℝ} (hδ : 0 < δ) {x : N} {T : ℝ} (hT : 0 ≤ T)
    (hX : ∀ p ∈ Icc 0 T, |f (Φ p x)| < δ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Φ p x) (X (Φ p x)) = (0 : ℝ)) :
    (∀ p ∈ Icc 0 T, f (Φ p x) = f x) ∨ (δ ≤ f x ∧ δ ≤ f (Φ T x)) ∨
      (f x ≤ -δ ∧ f (Φ T x) ≤ -δ) := by
  have hc : Continuous fun p => f (Φ p x) :=
    hf.continuous.comp (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  by_cases hq : ∃ q ∈ Icc 0 T, |f (Φ q x)| < δ
  · obtain ⟨q, hq, hqδ⟩ := hq
    have key := eq_of_locally_eq hc hq fun r hr he =>
      eventually_flow_eq hΦ hf hr (O := {y | |f y| < δ})
        (isOpen_lt hf.continuous.abs continuous_const) (show |f (Φ r x)| < δ from he ▸ hqδ)
        fun p hp hpO => hX p hp hpO
    exact Or.inl fun p hp => by
      rw [key p hp, ← key 0 (left_mem_Icc.2 hT), hΦ.map_zero]
  · push Not at hq
    have h0 := hq 0 (left_mem_Icc.2 hT)
    have h1 := hq T (right_mem_Icc.2 hT)
    rw [hΦ.map_zero] at h0
    rcases le_abs'.1 h0 with h0 | h0 <;> rcases le_abs'.1 h1 with h1 | h1
    · exact Or.inr (Or.inr ⟨h0, h1⟩)
    · obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc hT hc.continuousOn
        (show (0 : ℝ) ∈ Icc (f (Φ 0 x)) (f (Φ T x)) by
          rw [hΦ.map_zero]; exact ⟨by linarith, by linarith⟩)
      exact absurd (hq p hp) (by simp [show f (Φ p x) = 0 from hp0, hδ])
    · obtain ⟨p, hp, hp0⟩ := intermediate_value_Icc' hT hc.continuousOn
        (show (0 : ℝ) ∈ Icc (f (Φ T x)) (f (Φ 0 x)) by
          rw [hΦ.map_zero]; exact ⟨by linarith, by linarith⟩)
      exact absurd (hq p hp) (by simp [show f (Φ p x) = 0 from hp0, hδ])
    · exact Or.inr (Or.inl ⟨h0, h1⟩)

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A flow under which the imaginary part of the sheet map stands still where it is small keeps
the value of the map where that is near one. -/
theorem flow_apply_eq (hφ : P.IsSheet φ) {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {δ : ℝ} {x : N} {T : ℝ} (hT : 0 ≤ T)
    (hside : ∀ p ∈ Icc 0 T, 0 ≤ P.height (Φ p x))
    (hX : ∀ p ∈ Icc 0 T, |(φ (Φ p x)).im| < δ → 0 < (φ (Φ p x)).re →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) (Φ p x) (X (Φ p x)) = (0 : ℝ))
    (h : |(φ x).im| < δ ∧ 0 < (φ x).re ∨ |(φ (Φ T x)).im| < δ ∧ 0 < (φ (Φ T x)).re) :
    φ (Φ T x) = φ x := by
  have hu := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  set O : Set N := {y | |(φ y).im| < δ ∧ 0 < (φ y).re}
  have hO : IsOpen O := (isOpen_lt hu.continuous.abs continuous_const).inter
    (isOpen_lt continuous_const hre)
  have hc : Continuous fun p => φ (Φ p x) :=
    hφ.contMDiff.continuous.comp
      (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨q, hq, hqO⟩ : ∃ q ∈ Icc 0 T, Φ q x ∈ O := h.elim
    (fun h => ⟨0, left_mem_Icc.2 hT, by rw [hΦ.map_zero]; exact h⟩)
    (fun h => ⟨T, right_mem_Icc.2 hT, h⟩)
  have key := eq_of_locally_eq hc hq fun r hr he => by
    have hrO : Φ r x ∈ O := by
      simpa only [O, mem_ofPred_eq, show φ (Φ r x) = φ (Φ q x) from he] using hqO
    have hev := nhdsWithin_le_nhds (s := Icc 0 T)
      ((hO.preimage (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun p => Φ p x)).mem_nhds hrO)
    filter_upwards [eventually_flow_eq hΦ hu hr hO hrO fun p hp hpO => hX p hp hpO.1 hpO.2,
      hev, self_mem_nhdsWithin] with r' h1 h2 h3
    exact hφ.apply_eq_apply (hside r' h3) (hside r hr) h1 h2.2 hrO.2
  rw [key T (right_mem_Icc.2 hT), ← key 0 (left_mem_Icc.2 hT), hΦ.map_zero]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A part of the piece at small values of a continuous function lies near its zeros. -/
theorem exists_pos_subset {V : Set N} (hV : IsOpen V) {S : Set N} (hS : IsCompact S) {f : N → ℝ}
    (hf : Continuous f) (h : ∀ x ∈ S, f x ≤ 0 → x ∈ V) :
    ∃ e > (0 : ℝ), ∀ x ∈ S, f x ≤ e → x ∈ V := by
  rcases (S \ V).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx _ => by_contra fun hv => he.le ⟨hx, hv⟩⟩
  obtain ⟨z, hz, hmin⟩ := (hS.diff hV).exists_isMinOn hne hf.continuousOn
  have hpos : 0 < f z := not_le.1 fun h' => hz.2 (h z hz.1 h')
  refine ⟨f z / 2, half_pos hpos, fun x hx hxe => by_contra fun hv => ?_⟩
  linarith [show f z ≤ f x from hmin ⟨hx, hv⟩]

variable [T2Space N] [SigmaCompactSpace N]

/-- The flow of given speeds of the height, of the imaginary part near the sheet and of the small
suture function, near a compact part of the edge. -/
private theorem exists_edgeFlow (hφ : P.IsSheet φ) {C : Set N} (hC : IsCompact C)
    (hCE : C ⊆ P.edge) (a b c : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N),
      IsFlowOf Φ X ∧ IsOpen V ∧ C ⊆ V ∧
        ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (X y) = a ∧
          (|(φ y).im| < δ → 0 < (φ y).re →
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y (X y) = b) ∧
          (|P.sign y| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (X y) = c) := by
  obtain ⟨δ, hδ, hδ1, hind⟩ := hφ.exists_pos_independent
  obtain ⟨Φ, X, V, hΦ, hV, hCV, hX⟩ := hφ.exists_adapted_flow hδ1 (z := fun _ => (0 : ℝ))
    contMDiff_const (r := 2) (fun x _ h => absurd h (by norm_num; linarith)) hind hC hCE a b c
  exact ⟨δ, ⟨hδ, hδ1⟩, Φ, X, V, hΦ, hV, hCV,
    fun y hy => ⟨(hX y hy).1, (hX y hy).2.1, (hX y hy).2.2.1⟩⟩

/-- **Down the band of the sutures.** -/
theorem exists_sutureFlow (hφ : P.IsSheet φ) :
    ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∃ e > (0 : ℝ), ∀ x, 0 ≤ P.height x → P.height x ≤ e → |P.sign x| ≤ e →
        ∀ r ∈ Icc 0 (P.sign x + e), P.height (Φ r x) = P.height x ∧
          P.sign (Φ r x) = P.sign x - r ∧
          (|(φ x).im| < e ∧ 0 < (φ x).re ∨ |(φ (Φ r x)).im| < e ∧ 0 < (φ (Φ r x)).re →
            φ (Φ r x) = φ x) := by
  obtain ⟨δ, hδ, Φ, X, V, hΦ, hV, hCV, hX⟩ :=
    exists_edgeFlow hφ P.isCompact_sutures (fun x hx => hx.1) 0 0 (-1)
  obtain ⟨e₁, he₁, hbox⟩ := exists_pos_subset hV P.isCompact_side
    (f := fun x => max (P.height x) |P.sign x|) (P.continuous_height.max P.continuous_sign.abs)
    fun x hx h => hCV ⟨le_antisymm ((le_max_left _ _).trans h) hx,
      abs_nonpos_iff.1 ((le_max_right _ _).trans h)⟩
  set e := min e₁ (δ / 2)
  have he : 0 < e := lt_min he₁ (half_pos hδ.1)
  have heδ : e < δ := (min_le_right _ _).trans_lt (half_lt_self hδ.1)
  refine ⟨Φ, hΦ.contMDiff.continuous, hΦ.map_zero, e, he, fun x hx hxe hsx r hr => ?_⟩
  set B : Set N := {y | 0 ≤ P.height y ∧ P.height y ≤ e ∧ |P.sign y| ≤ e}
  have hB : IsClosed B := (isClosed_le continuous_const P.continuous_height).inter
    ((isClosed_le P.continuous_height continuous_const).inter
      (isClosed_le P.continuous_sign.abs continuous_const))
  set V' : Set N := V ∩ {y | |P.sign y| < δ}
  have hBV : B ⊆ V' := fun y hy => ⟨hbox y hy.1 (max_le (hy.2.1.trans (min_le_left _ _))
    (hy.2.2.trans (min_le_left _ _))), show |P.sign y| < δ from hy.2.2.trans_lt heδ⟩
  have hlin : ∀ p, 0 ≤ p → (∀ q ∈ Icc 0 p, Φ q x ∈ V') →
      P.height (Φ p x) = P.height x ∧ P.sign (Φ p x) = P.sign x - p := by
    intro p hp hq
    refine ⟨?_, ?_⟩
    · rw [hΦ.apply_eq_add_mul P.isCompactSide.contMDiff (c := 0) fun q hq' => ?_, zero_mul,
        add_zero]
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq').1).1
    · rw [hΦ.apply_eq_add_mul P.contMDiff_sign (c := -1) fun q hq' => ?_]
      · ring
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq').1).2.2 (hq q hq').2
  have hmem := forall_mem_of_bootstrap hB
    (hV.inter (isOpen_lt P.continuous_sign.abs continuous_const)) hBV
    (γ := fun q => Φ q x) (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    (T := r) (by simp only [hΦ.map_zero]; exact ⟨hx, hxe, hsx⟩) fun p hp hq => by
      obtain ⟨h1, h2⟩ := hlin p hp.1 hq
      refine ⟨h1 ▸ hx, h1 ▸ hxe, ?_⟩
      rw [h2, abs_le]
      constructor <;> linarith [hp.1, hp.2, hr.2, (abs_le.1 hsx).2]
  obtain ⟨h1, h2⟩ := hlin r hr.1 fun q hq => hBV (hmem q hq)
  refine ⟨h1, h2, fun h => flow_apply_eq hφ hΦ (δ := δ) hr.1 (fun q hq => (hmem q hq).1)
    (fun q hq h3 h4 => (hX _ (hBV (hmem q hq)).1).2.1 h3 h4) ?_⟩
  exact h.imp (fun h => ⟨h.1.trans heδ, h.2⟩) fun h => ⟨h.1.trans heδ, h.2⟩

/-- **Down the collar of `R₋`.** -/
theorem exists_heightFlow (hφ : P.IsSheet φ) :
    ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∃ e > (0 : ℝ), ∀ x, P.height x ≤ e → P.sign x ≤ 0 →
        ∀ r ∈ Icc 0 (P.height x), P.height (Φ r x) = P.height x - r ∧
          (P.sign (Φ r x) = P.sign x ∨ P.sign x ≤ -e ∧ P.sign (Φ r x) ≤ -e) ∧
          (|(φ x).im| < e ∧ 0 < (φ x).re ∨ |(φ (Φ r x)).im| < e ∧ 0 < (φ (Φ r x)).re →
            φ (Φ r x) = φ x) := by
  obtain ⟨δ, hδ, Φ, X, V, hΦ, hV, hCV, hX⟩ :=
    exists_edgeFlow hφ P.isCompact_rMinus (fun x hx => hx.1) (-1) 0 0
  obtain ⟨e₁, he₁, hbox⟩ := exists_pos_subset hV P.isCompact_side
    (f := fun x => max (P.height x) (P.sign x)) (P.continuous_height.max P.continuous_sign)
    fun x hx h => hCV ⟨le_antisymm ((le_max_left _ _).trans h) hx, (le_max_right _ _).trans h⟩
  set e := min e₁ (δ / 2)
  have he : 0 < e := lt_min he₁ (half_pos hδ.1)
  have heδ : e < δ := (min_le_right _ _).trans_lt (half_lt_self hδ.1)
  refine ⟨Φ, hΦ.contMDiff.continuous, hΦ.map_zero, e, he, fun x hxe hsx r hr => ?_⟩
  set B : Set N := {y | 0 ≤ P.height y ∧ P.height y ≤ e ∧ P.sign y ≤ 0}
  have hB : IsClosed B := (isClosed_le continuous_const P.continuous_height).inter
    ((isClosed_le P.continuous_height continuous_const).inter
      (isClosed_le P.continuous_sign continuous_const))
  have hBV : B ⊆ V := fun y hy =>
    hbox y hy.1 (max_le (hy.2.1.trans (min_le_left _ _)) (hy.2.2.trans he₁.le))
  have hlin : ∀ p, 0 ≤ p → (∀ q ∈ Icc 0 p, Φ q x ∈ V) →
      P.height (Φ p x) = P.height x - p ∧
        (P.sign (Φ p x) = P.sign x ∨ P.sign x ≤ -e ∧ P.sign (Φ p x) ≤ -e) := by
    intro p hp hq
    refine ⟨?_, ?_⟩
    · rw [hΦ.apply_eq_add_mul P.isCompactSide.contMDiff (c := -1) fun q hq' => ?_]
      · ring
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq')).1
    · rcases flow_eq_or_le hΦ P.contMDiff_sign hδ.1 hp
        (fun q hq' => (hX _ (hq q hq')).2.2) with h | ⟨h, -⟩ | ⟨h, h'⟩
      · exact Or.inl (h p (right_mem_Icc.2 hp))
      · exact absurd (h.trans hsx) (not_le.2 hδ.1)
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hmem := forall_mem_of_bootstrap hB hV hBV (γ := fun q => Φ q x)
    (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)) (T := r)
    (by simp only [hΦ.map_zero]; exact ⟨le_trans hr.1 hr.2, hxe, hsx⟩) fun p hp hq => by
      obtain ⟨h1, h2⟩ := hlin p hp.1 hq
      refine ⟨?_, ?_, h2.elim (fun h => h ▸ hsx) fun h => h.2.trans (neg_nonpos.2 he.le)⟩
      · show 0 ≤ P.height (Φ p x)
        rw [h1]
        linarith [hp.2, hr.2]
      · show P.height (Φ p x) ≤ e
        rw [h1]
        linarith [hp.1]
  obtain ⟨h1, h2⟩ := hlin r hr.1 fun q hq => hBV (hmem q hq)
  refine ⟨h1, h2, fun h => flow_apply_eq hφ hΦ (δ := δ) hr.1 (fun q hq => (hmem q hq).1)
    (fun q hq h3 h4 => (hX _ (hBV (hmem q hq))).2.1 h3 h4) ?_⟩
  exact h.imp (fun h => ⟨h.1.trans heδ, h.2⟩) fun h => ⟨h.1.trans heδ, h.2⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near the sheet the imaginary part, with the height and the suture function where these are
small, is independent. -/
private theorem exists_pos_independent_sheet (hφ : P.IsSheet φ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ P.sheet φ,
      (|P.height x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y).im)) x)) ∧
      (|P.height x| ≤ δ → |P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) x)) := by
  have hh := P.isCompactSide.contMDiff
  have hu := hφ.contMDiff_im
  have hσ := P.contMDiff_sign
  have key : ∀ x ∈ P.sheet φ, ∀ᶠ q in 𝓝 ((0 : ℝ), x),
      (|P.height q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y).im)) q.2)) ∧
      (|P.height q.2| ≤ q.1 → |P.sign q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) q.2)) := by
    intro x hx
    have hlim : ∀ {f : N → ℝ}, Continuous f → 0 < |f x| → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        q.1 < |f q.2| := fun {f} hf h =>
      (continuous_fst.tendsto _).eventually_lt ((hf.abs.comp continuous_snd).tendsto _) h
    by_cases hh0 : P.height x = 0
    swap
    · filter_upwards [hlim hh.continuous (abs_pos.2 hh0)] with q hq
      exact ⟨fun h => absurd h hq.not_ge, fun h => absurd h hq.not_ge⟩
    have hA : ∀ᶠ q in 𝓝 ((0 : ℝ), x), Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y).im)) q.2) := (continuous_snd.tendsto _).eventually
      (eventually_surjective_mfderiv (hh.prodMk_space hu) (hφ.transverse x hh0 hx.2))
    by_cases hs0 : P.sign x = 0
    swap
    · filter_upwards [hA, hlim hσ.continuous (abs_pos.2 hs0)] with q hq hq'
      exact ⟨fun _ => hq, fun _ h => absurd h hq'.not_ge⟩
    filter_upwards [hA, (continuous_snd.tendsto ((0 : ℝ), x)).eventually
      (eventually_surjective_mfderiv (hh.prodMk_space (hσ.prodMk_space hu))
        (hφ.transverse_sutures x hh0 hs0 hx.2))] with q hq hq'
    exact ⟨fun _ => hq, fun _ _ => hq'⟩
  have hS : IsCompact (P.sheet φ) :=
    P.isCompact_side.inter_right (isClosed_eq hφ.contMDiff.continuous continuous_const)
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_abs_le
    (hS.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ y => (|P.height y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y).im)) y)) ∧
      (|P.height y| ≤ τ → |P.sign y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) y))) key)
  have h0 : 0 < min r (1 / 2) := lt_min hr one_half_pos
  exact ⟨_, ⟨h0, (min_le_right _ _).trans_lt one_half_lt_one⟩,
    hrP _ (by rw [abs_of_pos h0]; exact min_le_left _ _)⟩

/-- **Down the tube of the sheet.** -/
theorem exists_collarFlow (hφ : P.IsSheet φ) :
    ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∃ e > (0 : ℝ), ∀ x, 0 ≤ P.height x → 0 < (φ x).re → (φ x).im ≤ e →
        ∀ r ∈ Icc 0 ((φ x).im + e), (φ (Φ r x)).im = (φ x).im - r ∧ 0 < (φ (Φ r x)).re ∧
          (P.height (Φ r x) = P.height x ∨ e ≤ P.height x ∧ e ≤ P.height (Φ r x)) ∧
          (P.height x < e → P.sign (Φ r x) = P.sign x ∨
            (e ≤ P.sign x ∧ e ≤ P.sign (Φ r x)) ∨ P.sign x ≤ -e ∧ P.sign (Φ r x) ≤ -e) := by
  obtain ⟨δ, hδ, hind⟩ := exists_pos_independent_sheet hφ
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y v = (-1 : ℝ) ∧
      (|P.height y| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ)) ∧
      (|P.height y| < δ → |P.sign y| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = (0 : ℝ))}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {c : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = c →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = c →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = c := fun {f c} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t c).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h => key (hv.2.1 h) (hw.2.1 h),
      fun h h' => key (hv.2.2 h h') (hw.2.2 h h')⟩
  have hpair : ∀ {f : N → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : N → V}
      {y : N}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g y →
      ∀ {v : TangentSpace (𝓡 3) y} {p : ℝ × V},
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y v = p →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = p.1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, V) g y v = p.2 :=
    fun {f V _ _ g y} hf hg {v p} h => by
      have h' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y
          ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).prod (mfderiv (𝓡 3) 𝓘(ℝ, V) g y)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
      rw [h'.mfderiv] at h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  have hS : IsCompact (P.sheet φ) :=
    P.isCompact_side.inter_right (isClosed_eq hφ.contMDiff.continuous continuous_const)
  obtain ⟨Φ, X, V, hΦ, hV, hCV, hX⟩ := exists_flow_mem_of_local hS Q hQ fun x hx => by
    by_cases hxh : |P.height x| ≤ δ
    · by_cases hxs : |P.sign x| ≤ δ
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (hh.prodMk_space (hσ.prodMk_space hu)).contMDiffOn (mem_univ x) ((hind x hx).2 hxh hxs)
          ((0 : ℝ), (0 : ℝ), (-1 : ℝ))
        refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
        have h := hpair (hd hh y) (((hσ.prodMk_space hu) y).mdifferentiableAt (by simp))
          (hYv y hy)
        have h' := hpair (hd hσ y) (hd hu y) h.2
        exact ⟨h'.2, fun _ => h.1, fun _ _ => h'.1⟩
      · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
          (hh.prodMk_space hu).contMDiffOn (mem_univ x) ((hind x hx).1 hxh) ((0 : ℝ), (-1 : ℝ))
        refine ⟨U ∩ {y | δ < |P.sign y|}, Y,
          hU.inter (isOpen_lt continuous_const hσ.continuous.abs), ⟨hxU, not_le.1 hxs⟩,
          hY.mono inter_subset_left, fun y hy => ?_⟩
        have h := hpair (hd hh y) (hd hu y) (hYv y hy.1)
        exact ⟨h.2, fun _ => h.1, fun _ h' => absurd hy.2 h'.not_gt⟩
    · have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) x) :=
        LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) x).toLinearMap)
          fun h => hφ.regular x hx.1 hx.2 (ContinuousLinearMap.coe_injective h)
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hu.contMDiffOn (mem_univ x) h1 (-1 : ℝ)
      exact ⟨U ∩ {y | δ < |P.height y|}, Y,
        hU.inter (isOpen_lt continuous_const hh.continuous.abs), ⟨hxU, not_le.1 hxh⟩,
        hY.mono inter_subset_left, fun y hy => ⟨hYv y hy.1, fun h => absurd hy.2 h.not_gt,
          fun h _ => absurd hy.2 h.not_gt⟩⟩
  obtain ⟨e₁, he₁, hbox⟩ := exists_pos_subset (hV.inter (isOpen_lt continuous_const hre))
    (P.isCompact_side.inter_right (isClosed_le continuous_const hre))
    (f := fun x => |(φ x).im|) hu.continuous.abs fun x hx h => by
      have h1 := hφ.eq_one_of_im_eq_zero hx.1 (abs_nonpos_iff.1 h) hx.2
      exact ⟨hCV ⟨hx.1, h1⟩, show 0 < (φ x).re by simp [h1]⟩
  set e := min e₁ δ
  have he : 0 < e := lt_min he₁ hδ.1
  refine ⟨Φ, hΦ.contMDiff.continuous, hΦ.map_zero, e, he, fun x hx hxr hxe r hr => ?_⟩
  set B : Set N := {y | 0 ≤ P.height y ∧ 0 ≤ (φ y).re ∧ |(φ y).im| ≤ e₁}
  have hB : IsClosed B := (isClosed_le continuous_const P.continuous_height).inter
    ((isClosed_le continuous_const hre).inter (isClosed_le hu.continuous.abs continuous_const))
  have hBV : B ⊆ V ∩ {y | 0 < (φ y).re} := fun y hy => hbox y ⟨hy.1, hy.2.1⟩ hy.2.2
  have hlin : ∀ p, 0 ≤ p → (∀ q ∈ Icc 0 p, Φ q x ∈ V ∩ {y | 0 < (φ y).re}) →
      (φ (Φ p x)).im = (φ x).im - p ∧
        (P.height (Φ p x) = P.height x ∨ e ≤ P.height x ∧ e ≤ P.height (Φ p x)) := by
    intro p hp hq
    refine ⟨?_, ?_⟩
    · rw [hΦ.apply_eq_add_mul hu (c := -1) fun q hq' => ?_]
      · ring
      rw [uIcc_of_le hp] at hq'
      exact (hX _ (hq q hq').1).1
    · rcases flow_eq_or_le hΦ hh hδ.1 hp (fun q hq' => (hX _ (hq q hq').1).2.1) with
        h | ⟨h, h'⟩ | ⟨h, -⟩
      · exact Or.inl (h p (right_mem_Icc.2 hp))
      · exact Or.inr ⟨(min_le_right _ _).trans h, (min_le_right _ _).trans h'⟩
      · linarith [hδ.1]
  have hmem := forall_mem_of_bootstrap hB (hV.inter (isOpen_lt continuous_const hre)) hBV
    (γ := fun q => Φ q x)
    (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)) (T := r)
    (by
      simp only [hΦ.map_zero]
      exact ⟨hx, hxr.le, abs_le.2 ⟨by linarith [hr.1, hr.2, min_le_left e₁ δ],
        hxe.trans (min_le_left _ _)⟩⟩)
    fun p hp hq => by
      obtain ⟨h1, h2⟩ := hlin p hp.1 hq
      refine ⟨h2.elim (fun h => h ▸ hx) fun h => he.le.trans h.2,
        (hq p (right_mem_Icc.2 hp.1)).2.le, ?_⟩
      rw [h1, abs_le]
      constructor <;> linarith [hp.1, hp.2, hr.2, hxe, min_le_left e₁ δ]
  have hall : ∀ q ∈ Icc 0 r, Φ q x ∈ V ∩ {y | 0 < (φ y).re} := fun q hq => hBV (hmem q hq)
  obtain ⟨h1, h2⟩ := hlin r hr.1 hall
  refine ⟨h1, (hall r (right_mem_Icc.2 hr.1)).2, h2, fun hxh => ?_⟩
  have hheight : ∀ q ∈ Icc 0 r, |P.height (Φ q x)| < δ := fun q hq => by
    rcases (hlin q hq.1 fun q' hq' => hall q' ⟨hq'.1, hq'.2.trans hq.2⟩).2 with h | ⟨h, -⟩
    · rw [h, abs_of_nonneg hx]
      exact hxh.trans_le (min_le_right _ _)
    · exact absurd h (not_le.2 hxh)
  rcases flow_eq_or_le hΦ hσ hδ.1 hr.1
    (fun q hq h' => (hX _ (hall q hq).1).2.2 (hheight q hq) h') with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl (h r (right_mem_Icc.2 hr.1))
  · exact Or.inr (Or.inl ⟨(min_le_right _ _).trans h, (min_le_right _ _).trans h'⟩)
  · exact Or.inr (Or.inr ⟨h.trans (neg_le_neg (min_le_right _ _)),
      h'.trans (neg_le_neg (min_le_right _ _))⟩)

end FarFloer.FibredDetection
