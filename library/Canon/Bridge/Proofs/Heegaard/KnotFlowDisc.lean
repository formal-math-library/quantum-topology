/-
Half discs swept out by a gradient-like flow from an arc of its middle surface.
-/
import Canon.Lemmas.Manifold3.PushedArc
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Middle

/-!
# Pushed arcs from a flow

An arc of the middle surface of a flow whose points all come from the source sweeps out, under
the flow run backwards, a cone with apex at the source. Its sides are the orbits over the two end
points, so their union with the source is the arc pushed into the side below.

## Main results

* `HeegaardFlow.MiddleSurface.exists_forall_collar_mem`: over a compact set the orbits tend to
  the source uniformly;
* `HeegaardFlow.MiddleSurface.isPushedArc_cone`: the pushed arc;
* `HeegaardFlow.MiddleSurface.range_inter_sideBelow`: a carried knot below the middle surface.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The source lies off the collar. -/
theorem source_notMem_range_collar : H.source ∉ range m.collar := fun h =>
  (m.mem_range_iff.1 h).1 (.inl (H.mem_zeros_zero_iff.2 rfl))

/-- The source lies in the side below every time. -/
theorem source_mem_sideBelow (c : ℝ) : H.source ∈ m.sideBelow c :=
  .inl (.inl (H.mem_zeros_zero_iff.2 rfl))

/-- A point of the middle surface which comes from no saddle of index one comes from the
source. -/
theorem mem_comingFrom_source {y : m.surface.carrier}
    (hy : ∀ q ∈ H.zeros 1, y ∉ m.comingFrom q) : y ∈ m.comingFrom H.source := by
  have e : (fun t => m.collar (y, t)) = fun t => H.flow t (m.collar (y, 0)) :=
    funext (m.collar_eq_flow y)
  rcases H.exists_tendsto_atBot_of_mem_lowPart (H.mem_lowPart_iff.2
    (m.mem_range_iff.1 (mem_range_self (y, (0 : ℝ)))).2) with h | ⟨q, hq, h⟩
  · exact (congrArg (Tendsto · atBot (𝓝 H.source)) e).mpr h
  · exact absurd ((congrArg (Tendsto · atBot (𝓝 q)) e).mpr h) (hy q hq)

/-- Over a compact set of points which come from the source, the orbits tend to it uniformly. -/
theorem exists_forall_collar_mem {S : Set m.surface.carrier} (hS : IsCompact S)
    (hsub : S ⊆ m.comingFrom H.source) {U : Set M.carrier} (hU : U ∈ 𝓝 H.source) :
    ∃ T : ℝ, ∀ y ∈ S, ∀ t ≤ T, m.collar (y, t) ∈ U := by
  obtain ⟨V, hV, hVU⟩ := H.exists_mem_nhds_source_past hU
  refine hS.induction_on (p := fun A => ∃ T : ℝ, ∀ y ∈ A, ∀ t ≤ T, m.collar (y, t) ∈ U)
    ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
    (fun A A' hA ⟨T, hT⟩ => ⟨T, fun y hy => hT y (hA hy)⟩)
    (fun A A' ⟨T, hT⟩ ⟨T', hT'⟩ => ⟨min T T', fun y hy t ht => hy.elim
      (fun hy => hT y hy t (ht.trans (min_le_left _ _)))
      fun hy => hT' y hy t (ht.trans (min_le_right _ _))⟩) fun y hy => ?_
  obtain ⟨T, hT⟩ := ((hsub hy).eventually (interior_mem_nhds.2 hV)).exists
  have hc : Continuous fun y => m.collar (y, T) :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage hc).mem_nhds hT),
    T, fun y' hy' t ht => ?_⟩
  have := hVU _ (interior_subset hy') (t - T) (sub_nonpos.2 ht)
  rwa [m.flow_collar, sub_add_cancel] at this

/-- The height of the point of the cone over a point of the half disc. -/
private def coneHeight (u : ℂ) : ℝ := 1 - u.im ^ 2 / (1 + |u.re|)

private theorem coneHeight_spec {u : ℂ} (hu : ‖u‖ ≤ 1) :
    |u.re| ≤ coneHeight u ∧ coneHeight u ≤ 1 ∧ (coneHeight u = 1 ↔ u.im = 0) ∧
      (coneHeight u = |u.re| ↔ ‖u‖ = 1) := by
  have h := (Manifold3.norm_le_one_iff_sq u).1 hu
  have ha : 0 < 1 + |u.re| := by positivity
  have key : coneHeight u - |u.re| = (1 - (u.re ^ 2 + u.im ^ 2)) / (1 + |u.re|) := by
    rw [coneHeight, eq_div_iff ha.ne', sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', ← sq_abs u.re]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (1 - (u.re ^ 2 + u.im ^ 2)) / (1 + |u.re|) := div_nonneg (by linarith) ha.le
    linarith
  · exact sub_le_self _ (by positivity)
  · simp [coneHeight, ha.ne']
  · rw [← sub_eq_zero, key, div_eq_zero_iff, Manifold3.norm_eq_one_iff_sq, sub_eq_zero]
    simp [ha.ne', eq_comm]

private theorem continuous_coneHeight : Continuous coneHeight :=
  continuous_const.sub ((Complex.continuous_im.pow 2).div
    (continuous_const.add Complex.continuous_re.abs) fun u => by positivity)

private theorem coneHeight_inj {u u' : ℂ} (hu : 0 ≤ u.im) (hu' : 0 ≤ u'.im)
    (hre : u.re = u'.re) (h : coneHeight u = coneHeight u') : u = u' := by
  refine Complex.ext hre ?_
  rw [coneHeight, coneHeight, hre, sub_right_inj,
    div_left_inj' (by positivity : (1 + |u'.re|) ≠ 0)] at h
  exact (sq_eq_sq₀ hu hu').1 h

variable (c : ℝ → m.surface.carrier)

/-- The cone over an arc with apex at the source. -/
private def cone (u : ℂ) : M.carrier :=
  if coneHeight u = 0 then H.source
  else m.collar (c (u.re / coneHeight u), Real.log (coneHeight u))

variable {m c}

/-- An arc of the middle surface whose points come from the source, with its interior pushed
below along the flow: the orbits over its two ends with the source. -/
theorem isPushedArc_cone (hc : ContinuousOn c (Icc (-1) 1)) (hci : InjOn c (Icc (-1) 1))
    (hsrc : MapsTo c (Icc (-1) 1) (m.comingFrom H.source)) {U C : Set M.carrier}
    (hU : m.sideBelow 0 ∩ U = m.collar '' (univ ×ˢ {0}))
    (hC : ∀ x ∈ Icc (-1 : ℝ) 1, m.collar (c x, 0) ∉ C) :
    Manifold3.IsPushedArc (m.sideBelow 0) U C (m.collar (c (-1), 0)) (m.collar (c 1, 0))
      (insert H.source (m.collar '' ({c (-1), c 1} ×ˢ Iic 0))) := by
  set S : Set ℂ := {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}
  have hpos : ∀ u ∈ S, 0 ≤ coneHeight u := fun u hu =>
    (abs_nonneg _).trans (coneHeight_spec hu.1).1
  have harg : ∀ u ∈ S, u.re / coneHeight u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (hpos u hu)]
    exact div_le_one_of_le₀ (coneHeight_spec hu.1).1 (hpos u hu)
  have hside : m.cone c '' S ⊆ m.sideBelow 0 := by
    rintro _ ⟨u, hu, rfl⟩
    unfold cone
    split_ifs
    · exact m.source_mem_sideBelow 0
    · exact m.collar_mem_sideBelow_iff.2
        (Real.log_nonpos (hpos u hu) (coneHeight_spec hu.1).2.1)
  have hmemU : ∀ u ∈ S, m.cone c u ∈ U ↔ u.im = 0 := fun u hu => by
    obtain ⟨-, -, h1, -⟩ := coneHeight_spec hu.1
    constructor
    · intro h
      have h' : m.cone c u ∈ m.collar '' (univ ×ˢ {0}) := hU ▸ ⟨hside (mem_image_of_mem _ hu), h⟩
      obtain ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, e⟩ := h'
      unfold cone at e
      split_ifs at e with h0
      · exact absurd ⟨_, e⟩ m.source_notMem_range_collar
      · have e' : (0 : ℝ) = Real.log (coneHeight u) := congrArg Prod.snd (m.injective e)
        exact h1.1 (Real.eq_one_of_pos_of_log_eq_zero ((hpos u hu).lt_of_ne' h0) e'.symm)
    · intro h
      have h1' := h1.2 h
      rw [cone, if_neg (by rw [h1']; exact one_ne_zero), h1', Real.log_one]
      exact (hU.symm.le ⟨(_, 0), ⟨mem_univ _, rfl⟩, rfl⟩).2
  have hbase : ∀ u : ℂ, u.im = 0 → m.cone c u = m.collar (c u.re, 0) := fun u hu => by
    simp [cone, coneHeight, hu]
  refine ⟨m.cone c, fun u hu => ?_, fun u hu u' hu' e => ?_, hside, hmemU, ?_, ?_, ?_,
    fun u hu h => ?_⟩
  · by_cases h0 : coneHeight u = 0
    · rw [ContinuousWithinAt, cone, if_pos h0]
      intro W hW
      obtain ⟨T, hT⟩ := m.exists_forall_collar_mem
        (isCompact_Icc.image_of_continuousOn hc) hsrc.image_subset hW
      have hev : ∀ᶠ u' in 𝓝 u, coneHeight u' < Real.exp T :=
        continuous_coneHeight.continuousAt.eventually (gt_mem_nhds (h0 ▸ Real.exp_pos T))
      refine mem_map.2 (mem_nhdsWithin_iff_eventually.2 (hev.mono fun u' hu' huS => ?_))
      show m.cone c u' ∈ W
      unfold cone
      split_ifs with h
      · exact mem_of_mem_nhds hW
      · refine hT _ (mem_image_of_mem c (harg u' huS)) _ ?_
        rw [← Real.log_exp T]
        exact Real.log_le_log ((hpos u' huS).lt_of_ne' h) hu'.le
    · have hev : {v | coneHeight v ≠ 0} ∈ 𝓝 u :=
        (isOpen_ne_fun continuous_coneHeight continuous_const).mem_nhds h0
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (mem_of_superset (mem_nhdsWithin_of_mem_nhds hev) fun v hv => if_neg hv) (if_neg h0)
      refine m.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp_continuousWithinAt ?_
      refine (ContinuousWithinAt.comp (f := fun v : ℂ => v.re / coneHeight v) (hc _ (harg u hu))
        (Complex.continuous_re.continuousAt.div
          continuous_coneHeight.continuousAt h0).continuousWithinAt harg).prodMk ?_
      exact (continuous_coneHeight.continuousAt.log h0).continuousWithinAt
  · unfold cone at e
    have hzero : ∀ v ∈ S, coneHeight v = 0 → v.re = 0 := fun v hv h => by
      have := (coneHeight_spec hv.1).1
      exact abs_nonpos_iff.1 (this.trans h.le)
    split_ifs at e with h h' h'
    · exact coneHeight_inj hu.2 hu'.2 ((hzero u hu h).trans (hzero u' hu' h').symm)
        (h.trans h'.symm)
    · exact absurd ⟨_, e.symm⟩ m.source_notMem_range_collar
    · exact absurd ⟨_, e⟩ m.source_notMem_range_collar
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (m.injective e)
      have hy : coneHeight u = coneHeight u' := Real.log_injOn_pos
        ((hpos u hu).lt_of_ne' h) ((hpos u' hu').lt_of_ne' h') e2
      refine coneHeight_inj hu.2 hu'.2 ?_ hy
      have := hci (harg u hu) (harg u' hu') e1
      rwa [hy, div_left_inj' h'] at this
  · simpa using hbase (-1) (by simp)
  · simpa using hbase 1 (by simp)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      obtain ⟨-, hle, -, hrim⟩ := coneHeight_spec hu1.le
      unfold cone
      rw [hrim.2 hu1] at hle ⊢
      split_ifs with h
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨(_, _), ⟨?_, Real.log_nonpos (abs_nonneg _) hle⟩, rfl⟩
        rcases abs_choice u.re with e | e
        · exact Or.inr (congrArg c (by rw [e, div_self (e ▸ h)]))
        · exact Or.inl (congrArg c (by rw [e, div_neg, div_self (fun h0 => h (by simp [h0]))]))
    · rintro _ (rfl | ⟨⟨y, t⟩, ⟨hy, ht : t ≤ 0⟩, rfl⟩)
      · exact ⟨Complex.I, ⟨Complex.norm_I, by simp⟩, if_pos (by simp [coneHeight])⟩
      · have he : 0 < Real.exp t := Real.exp_pos t
        have he1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
        obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, |ε| = 1 ∧ c ε = y := by
          rcases hy with hy | hy
          exacts [⟨-1, by simp, hy.symm⟩, ⟨1, by simp, hy.symm⟩]
        have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
        let u : ℂ := ⟨ε * Real.exp t, √(1 - Real.exp t ^ 2)⟩
        have hu : ‖u‖ = 1 := by
          rw [Manifold3.norm_eq_one_iff_sq, Real.sq_sqrt (by nlinarith), mul_pow, hε2]
          ring
        have hh : coneHeight u = Real.exp t := by
          rw [(coneHeight_spec hu.le).2.2.2.2 hu]
          simp [u, abs_mul, hε]
        refine ⟨u, ⟨hu, Real.sqrt_nonneg _⟩, ?_⟩
        rw [cone, hh, if_neg he.ne', Real.log_exp]
        simp [u, he.ne']
  · rw [hbase u h]
    exact hC u.re (abs_le.1 ((Complex.abs_re_le_norm u).trans hu.1))

variable {K : Circle → M.carrier}

/-- Below the middle surface a carried knot consists of the source and of the orbits over the
points in which it meets the surface. -/
theorem range_inter_sideBelow (m : H.MiddleSurface) (h : H.toLinearZeroFlow.CarriesKnot K) :
    range K ∩ m.sideBelow 0 =
      insert H.source (m.collar '' ({y | m.collar (y, 0) ∈ range K} ×ˢ Iic 0)) := by
  have hflow : ∀ y t, m.collar (y, t) ∈ range K ↔ m.collar (y, 0) ∈ range K := fun y t => by
    rw [m.collar_mem_range_iff h, m.collar_mem_range_iff h]
  refine subset_antisymm ?_ (insert_subset
    ⟨⟨1, H.mem_zeros_zero_iff.1 h.source_mem⟩, m.source_mem_sideBelow 0⟩ ?_)
  · rintro _ ⟨⟨z, rfl⟩, hz | ⟨⟨y, t⟩, ⟨-, ht⟩, e⟩⟩
    · by_cases h1 : z = 1
      · exact Or.inl (h1 ▸ H.mem_zeros_zero_iff.1 h.source_mem)
      · exact absurd hz (h.notMem_lowGraph h1)
    · exact Or.inr ⟨(y, t), ⟨(hflow y t).1 ⟨z, e.symm⟩, ht⟩, e⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact ⟨(hflow y t).2 hy, m.collar_mem_sideBelow_iff.2 ht⟩

end Canon.HeegaardFlow.MiddleSurface

end
