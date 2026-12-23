/-
The surface of a tube with tunnels without a slope circle and one circle around each tunnel.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TunnelSurface

/-!
# Cutting the surface of a tube with tunnels

A closed subset of the boundary torus that misses the closed feet and leaves the torus connected,
together with one parallel circle on the side of each tunnel, leaves the surface connected: the
torus without the closed feet is connected, and each half side hangs on it along its rim.

## Main results

* `FloerAnalysis.Surgery.isConnected_surface_diff`.
-/

open scoped Manifold Topology
open Set Filter Metric Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FloerAnalysis.Surgery

/-- A preconnected set stays so without a closed piece that has, in an open set around it, a
connected neighbourhood once removed. -/
theorem isPreconnected_diff_of_isConnected {α : Type*} [TopologicalSpace α] {A U D : Set α}
    (hA : IsPreconnected A) (hU : IsOpen U) (hD : IsClosed D) (hDU : D ⊆ U)
    (h : IsConnected ((A ∩ U) \ D)) : IsPreconnected (A \ D) := by
  intro u v hu hv hcov hau hav
  by_contra hne
  obtain ⟨u, v, hu, hv, hcov, hav, hUu, hne⟩ : ∃ u v, IsOpen u ∧ IsOpen v ∧ A \ D ⊆ u ∪ v ∧
      ((A \ D) ∩ v).Nonempty ∧ (A ∩ U) \ D ⊆ u ∧ ¬((A \ D) ∩ (u ∩ v)).Nonempty := by
    by_contra hall
    refine h.nonempty.elim fun x hx => ?_
    have hx' : x ∈ A \ D := ⟨hx.1.1, hx.2⟩
    have hempty : ¬((((A ∩ U) \ D)) ∩ (u ∩ v)).Nonempty := fun ⟨y, hy, hy'⟩ =>
      hne ⟨y, ⟨hy.1.1, hy.2⟩, hy'⟩
    have hsub : (A ∩ U) \ D ⊆ u ∪ v := fun y hy => hcov ⟨hy.1.1, hy.2⟩
    rcases hcov hx' with hxu | hxv
    · refine hall ⟨u, v, hu, hv, hcov, hav, fun y hy => (hsub hy).resolve_right fun hyv => ?_, hne⟩
      exact hempty (h.isPreconnected u v hu hv hsub ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩)
    · refine hall ⟨v, u, hv, hu, union_comm u v ▸ hcov, hau, fun y hy =>
        (hsub hy).resolve_left fun hyu => ?_, by rwa [inter_comm v u]⟩
      exact hempty (h.isPreconnected u v hu hv hsub ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩)
  obtain ⟨a, ha, hav'⟩ := hav
  obtain ⟨b, hb⟩ := h.nonempty
  obtain ⟨x, hx, hxu, hxv⟩ := hA ((u ∩ Dᶜ) ∪ U) (v ∩ Dᶜ)
    ((hu.inter hD.isOpen_compl).union hU) (hv.inter hD.isOpen_compl)
    (fun y hy => by
      by_cases hyD : y ∈ D
      · exact Or.inl (Or.inr (hDU hyD))
      · exact (hcov ⟨hy, hyD⟩).imp (fun hyu => Or.inl ⟨hyu, hyD⟩) fun hyv => ⟨hyv, hyD⟩)
    ⟨b, hb.1.1, Or.inr hb.1.2⟩ ⟨a, ha.1, hav', ha.2⟩
  refine hne ⟨x, ⟨hx, hxv.2⟩, ?_, hxv.1⟩
  exact hxu.elim (fun h => h.1) fun hxU => hUu ⟨⟨hx, hxU⟩, hxv.2⟩

/-- The closed feet of a tunnel: the closed unit discs of the planes `|z| = 1`. -/
def closedFeet : Set E3 :=
  {q | |q 2| = 1 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}

/-- The closed feet are compact. -/
theorem isCompact_closedFeet : IsCompact closedFeet := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
    ((isClosed_eq (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const))
    fun y hy => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hy.2, (sq_abs (y 2)).symm.trans (by rw [hy.1, one_pow] : |y 2| ^ 2 = 1)]

/-- The height of an end: `1` for `true` and `-1` for `false`. -/
def endHeight (b : Bool) : ℝ := if b then 1 else -1

/-- The height of an end has absolute value one. -/
theorem abs_endHeight (b : Bool) : |endHeight b| = 1 := by cases b <;> simp [endHeight]

/-- A height of absolute value one is that of an end. -/
theorem exists_endHeight_eq {z : ℝ} (hz : |z| = 1) : ∃ b, z = endHeight b := by
  rcases eq_or_eq_neg_of_abs_eq hz with h | h
  exacts [⟨true, h⟩, ⟨false, by simp [endHeight, h]⟩]

/-- A point of an end plane at squared distance `ρ` from the axis. -/
def planePoint (b : Bool) (ρ : ℝ) (u : Circle) : E3 :=
  WithLp.toLp 2 ![√ρ * (u : ℂ).re, √ρ * (u : ℂ).im, endHeight b]

/-- The points of an end plane depend continuously on distance and angle. -/
theorem continuous_planePoint (b : Bool) : Continuous fun x : ℝ × Circle => planePoint b x.1 x.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun p : ℝ × Circle => √p.1 := Real.continuous_sqrt.comp continuous_fst
  fin_cases i <;> simp <;> fun_prop

/-- The squared distance from the axis of a point of an end plane. -/
theorem planePoint_sq (b : Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Circle) :
    planePoint b ρ u 0 ^ 2 + planePoint b ρ u 1 ^ 2 = ρ ∧ planePoint b ρ u 2 = endHeight b := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  refine ⟨?_, by simp [planePoint]⟩
  simp only [planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt hρ]
  linear_combination ρ * h

/-- Every point of an end plane off the axis has such coordinates. -/
theorem exists_planePoint_eq {q : E3} {b : Bool} (hq : q 2 = endHeight b)
    (h0 : 0 < q 0 ^ 2 + q 1 ^ 2) : ∃ u, planePoint b (q 0 ^ 2 + q 1 ^ 2) u = q := by
  have hpos : 0 < √(q 0 ^ 2 + q 1 ^ 2) := Real.sqrt_pos.2 h0
  refine ⟨⟨((q 0 : ℂ) + q 1 * Complex.I) / √(q 0 ^ 2 + q 1 ^ 2),
    mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [norm_div, Complex.norm_add_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      div_self hpos.ne']
  · ext k
    fin_cases k <;> simp [planePoint, hq, Complex.div_ofReal_re, Complex.div_ofReal_im,
      mul_div_cancel₀ _ hpos.ne']

/-- At the ends of the segment the side is the unit circle of the end plane. -/
theorem sidePoint_endHeight (b : Bool) (u : Circle) :
    sidePoint (endHeight b) u = planePoint b 1 u := by
  simp [sidePoint, planePoint, sideSq_eq_one (abs_endHeight b)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {Γ : Set Y}

/-- A closed set missing the closed feet misses larger discs of the end planes. -/
theorem exists_radius_disjoint (hφ : IsTunnelCharts T.closedTube φ) (hΓ : IsClosed Γ)
    (hdis : Disjoint Γ (⋃ i, φ i '' closedFeet)) (i : Fin t) :
    ∃ R, 1 < R ∧ ∀ q : E3, |q 2| = 1 → q 0 ^ 2 + q 1 ^ 2 < R → φ i q ∉ Γ := by
  set P : Set E3 := (φ i ⁻¹' Γ ∩ {q | |q 2| = 1}) ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 2}
  have hPc : IsCompact P := by
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      (((hΓ.preimage (continuous_chart hφ i)).inter
        (isClosed_eq (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)).inter
        (isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const))
      fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : |y 2| = 1 := hy.1.2
    have h2 : y 0 ^ 2 + y 1 ^ 2 ≤ 2 := hy.2
    nlinarith [sq_abs (y 2)]
  rcases P.eq_empty_or_nonempty with h | h
  · refine ⟨2, one_lt_two, fun q hq hr hΓq => ?_⟩
    exact (h.subset (show q ∈ P from ⟨⟨hΓq, hq⟩, hr.le⟩)).elim
  · obtain ⟨q₀, hq₀, hmin⟩ := hPc.exists_isMinOn h
      (Continuous.continuousOn (by fun_prop : Continuous fun y : E3 => y 0 ^ 2 + y 1 ^ 2))
    have h1 : 1 < q₀ 0 ^ 2 + q₀ 1 ^ 2 := by
      by_contra! hle
      exact hdis.le_bot ⟨hq₀.1.1, mem_iUnion.2 ⟨i, q₀, ⟨hq₀.1.2, hle⟩, rfl⟩⟩
    exact ⟨q₀ 0 ^ 2 + q₀ 1 ^ 2, h1, fun q hq hr hΓq =>
      (hmin (show q ∈ P from ⟨⟨hΓq, hq⟩, hr.le.trans hq₀.2⟩)).not_gt hr⟩

variable [T2Space Y]

/-- The torus without a set and without the closed feet is connected when the torus without the
set is. -/
theorem isConnected_torus_diff_closedFeet (hφ : IsTunnelCharts T.closedTube φ) (hΓ : IsClosed Γ)
    (hdis : Disjoint Γ (⋃ i, φ i '' closedFeet)) (hconn : IsConnected (T.boundaryTorus 0 \ Γ)) :
    IsConnected ((T.boundaryTorus 0 \ Γ) \ ⋃ i, φ i '' closedFeet) := by
  classical
  choose R hR1 hR using exists_radius_disjoint hφ hΓ hdis
  set D : Fin t × Bool → Set Y := fun x =>
    φ x.1 '' {q | q 2 = endHeight x.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1} with hD
  have hDc : ∀ x, IsClosed (D x) := fun x => by
    refine (IsCompact.image ?_ (continuous_chart hφ x.1)).isClosed
    refine isCompact_closedFeet.of_isClosed_subset
      ((isClosed_eq (f := fun y : E3 => y 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const))
      fun y hy => ⟨?_, hy.2⟩
    rw [show y 2 = endHeight x.2 from hy.1, abs_endHeight]
  have hall : (⋃ i, φ i '' closedFeet) = ⋃ x ∈ (Finset.univ : Finset (Fin t × Bool)), D x := by
    ext y
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, hD, mem_image]
    constructor
    · rintro ⟨i, q, ⟨hq, hr⟩, rfl⟩
      obtain ⟨b, hb⟩ := exists_endHeight_eq hq
      exact ⟨(i, b), q, ⟨hb, hr⟩, rfl⟩
    · rintro ⟨x, q, ⟨hq, hr⟩, rfl⟩
      exact ⟨x.1, q, ⟨hq ▸ abs_endHeight x.2, hr⟩, rfl⟩
  rw [hall]
  suffices h : ∀ s : Finset (Fin t × Bool),
      IsConnected ((T.boundaryTorus 0 \ Γ) \ ⋃ x ∈ s, D x) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hconn
  | @insert x s hx ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    set U : Set Y := φ x.1 '' {q | 0 < endHeight x.2 * q 2 ∧ q 0 ^ 2 + q 1 ^ 2 < R x.1}
    have hU : IsOpen U := (isOpenEmbedding_chart hφ x.1).isOpenMap _
      ((isOpen_lt continuous_const (f := fun _ : E3 => (0 : ℝ)) (by fun_prop)).inter
        (isOpen_lt (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const))
    have hDU : D x ⊆ U := by
      rintro _ ⟨q, ⟨hq, hr⟩, rfl⟩
      refine mem_image_of_mem _ ⟨?_, hr.trans_lt (hR1 _)⟩
      rw [hq, ← abs_mul_abs_self, abs_endHeight, one_mul]
      exact one_pos
    have hann : (((T.boundaryTorus 0 \ Γ) \ ⋃ y ∈ s, D y) ∩ U) \ D x =
        φ x.1 '' ((fun y : ℝ × Circle => planePoint x.2 y.1 y.2) ''
          (Ioo 1 (R x.1) ×ˢ univ)) := by
      ext y
      constructor
      · rintro ⟨⟨⟨⟨hT, -⟩, -⟩, q, ⟨hq, hr⟩, rfl⟩, hnD⟩
        have h1 : |q 2| = 1 := (Set.ext_iff.1 (preimage_boundaryTorus hφ x.1) q).1 hT
        have h2 : q 2 = endHeight x.2 := by
          rcases eq_or_eq_neg_of_abs_eq h1 with h | h <;> rcases x with ⟨i, b⟩ <;> cases b <;>
            simp_all [endHeight] <;> linarith
        have h3 : 1 < q 0 ^ 2 + q 1 ^ 2 := not_le.1 fun hle => hnD (mem_image_of_mem _ ⟨h2, hle⟩)
        obtain ⟨u, hu⟩ := exists_planePoint_eq h2 (one_pos.trans h3)
        exact mem_image_of_mem _ ⟨(q 0 ^ 2 + q 1 ^ 2, u), ⟨⟨h3, hr⟩, mem_univ _⟩, hu⟩
      · rintro ⟨_, ⟨⟨ρ, u⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩, rfl⟩
        obtain ⟨hr, hz⟩ := planePoint_sq x.2 (zero_le_one.trans h1.le) u
        have habs : |planePoint x.2 ρ u 2| = 1 := by rw [hz, abs_endHeight]
        refine ⟨⟨⟨⟨(Set.ext_iff.1 (preimage_boundaryTorus hφ x.1) _).2 habs,
          hR x.1 _ habs (hr.trans_lt h2)⟩, ?_⟩, mem_image_of_mem _ ⟨?_, hr.trans_lt h2⟩⟩, ?_⟩
        · simp only [mem_iUnion, not_exists]
          rintro y - ⟨q, ⟨-, hq⟩, hqe⟩
          have hmem : planePoint x.2 ρ u ∈ {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1} :=
            (mem_iUnion_image_iff hφ).1 (mem_iUnion.2 ⟨y.1, q, hq, hqe⟩)
          rw [mem_ofPred_eq, hr] at hmem
          exact not_lt.2 hmem h1
        · rw [hz, ← abs_mul_abs_self, abs_endHeight, one_mul]
          exact one_pos
        · rintro ⟨q, ⟨-, hq⟩, hqe⟩
          rw [(hφ.1 x.1).2 hqe, hr] at hq
          exact not_lt.2 hq h1
    have hconn' : IsConnected ((((T.boundaryTorus 0 \ Γ) \ ⋃ y ∈ s, D y) ∩ U) \ D x) := by
      rw [hann]
      exact (((isConnected_Ioo (hR1 x.1)).prod isConnected_univ).image _
        (continuous_planePoint x.2).continuousOn).image _ (continuous_chart hφ x.1).continuousOn
    exact ⟨hconn'.nonempty.mono (sdiff_subset_sdiff_left inter_subset_left),
      isPreconnected_diff_of_isConnected ih.isPreconnected hU (hDc x) hDU hconn'⟩

/-- **The surface without a slope circle and a circle around each tunnel is connected.** -/
theorem isConnected_surface_diff (hφ : IsTunnelCharts T.closedTube φ) (hΓ : IsClosed Γ)
    (hΓT : Γ ⊆ T.boundaryTorus 0) (hdis : Disjoint Γ (⋃ i, φ i '' closedFeet))
    (hconn : IsConnected (T.boundaryTorus 0 \ Γ)) {c : Fin t → ℝ} (hc : ∀ i, |c i| < 1) :
    IsConnected (frontier (tunnelBody T φ) \
      ((⋃ i, range fun u => φ i (sidePoint (c i) u)) ∪ Γ)) := by
  have hP := isConnected_torus_diff_closedFeet hφ hΓ hdis hconn
  set P : Set Y := (T.boundaryTorus 0 \ Γ) \ ⋃ i, φ i '' closedFeet
  set I : Fin t × Bool → Set ℝ := fun x =>
    if x.2 then Ioc (c x.1) 1 else Ico (-1) (c x.1) with hI
  set H : Fin t × Bool → Set Y := fun x =>
    (fun y : ℝ × Circle => φ x.1 (sidePoint y.1 y.2)) '' (I x ×ˢ univ) with hH
  have hIend : ∀ x, endHeight x.2 ∈ I x := fun x => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hc x.1)
    rcases x with ⟨i, b⟩
    cases b <;> simp [hI, endHeight, h1, h2]
  have hIle : ∀ x, ∀ z ∈ I x, |z| ≤ 1 ∧ z ≠ c x.1 := fun x z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hc x.1)
    rcases x with ⟨i, b⟩
    cases b <;> simp [hI] at hz <;> obtain ⟨h3, h4⟩ := hz <;>
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by intro h; subst h; linarith⟩
  have hset : frontier (tunnelBody T φ) \
      ((⋃ i, range fun u => φ i (sidePoint (c i) u)) ∪ Γ) = P ∪ ⋃ x, H x := by
    rw [frontier_tunnelBody hφ]
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      rw [mem_union, not_or] at hn
      rcases hy with ⟨hT, hfeet⟩ | hside
      · by_cases hcl : y ∈ ⋃ i, φ i '' closedFeet
        · obtain ⟨i, q, ⟨hq, hr⟩, rfl⟩ := mem_iUnion.1 hcl
          have hr1 : q 0 ^ 2 + q 1 ^ 2 = 1 := le_antisymm hr (not_lt.1 fun h =>
            hfeet (mem_iUnion.2 ⟨i, q, ⟨hq, h⟩, rfl⟩))
          obtain ⟨b, hb⟩ := exists_endHeight_eq hq
          obtain ⟨u, hu⟩ := exists_planePoint_eq hb (hr1 ▸ one_pos)
          refine Or.inr (mem_iUnion.2 ⟨(i, b), (endHeight b, u), ⟨hIend (i, b), mem_univ _⟩, ?_⟩)
          rw [hr1] at hu
          simp only [sidePoint_endHeight, hu]
        · exact Or.inl ⟨⟨hT, hn.2⟩, hcl⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hside
        rw [tunnelSide_eq] at hq
        obtain ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := hq
        have hne : z ≠ c i := fun h => hn.1 (mem_iUnion.2 ⟨i, u, by rw [← h]⟩)
        rcases hne.lt_or_gt with h | h
        · exact Or.inr (mem_iUnion.2 ⟨(i, false), (z, u), ⟨by simp [hI, hz.1.le, h], mem_univ _⟩,
            rfl⟩)
        · exact Or.inr (mem_iUnion.2 ⟨(i, true), (z, u), ⟨by simp [hI, hz.2.le, h], mem_univ _⟩,
            rfl⟩)
    · rintro (⟨⟨hT, hΓy⟩, hcl⟩ | hy)
      · refine ⟨Or.inl ⟨hT, fun h => hcl ?_⟩, ?_⟩
        · exact iUnion_mono (fun i => image_mono fun q (hq : q ∈ tunnelFeet) =>
            (⟨hq.1, hq.2.le⟩ : q ∈ closedFeet)) h
        · rintro (h | h)
          · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
            have : sidePoint (c i) u ∈ {q : E3 | |q 2| = 1} := preimage_boundaryTorus hφ i ▸ hT
            rw [mem_ofPred_eq, sidePoint_two] at this
            exact (hc i).ne this
          · exact hΓy h
      · obtain ⟨x, ⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨hz1, hz2⟩ := hIle x z hz
        refine ⟨?_, ?_⟩
        · rcases hz1.lt_or_eq with h | h
          · exact Or.inr (mem_iUnion.2 ⟨x.1, _, tunnelSide_eq ▸
              mem_image_of_mem (fun p : ℝ × Circle => sidePoint p.1 p.2)
                (⟨abs_lt.1 h, mem_univ _⟩ : (z, u) ∈ Ioo (-1 : ℝ) 1 ×ˢ univ), rfl⟩)
          · refine Or.inl ⟨(Set.ext_iff.1 (preimage_boundaryTorus hφ x.1) _).2
              (by rw [mem_ofPred_eq, sidePoint_two, h]), fun hf => ?_⟩
            have h' : sidePoint z u ∈ tunnelFeet := (mem_iUnion_image_iff hφ).1 hf
            have := h'.2
            rw [sidePoint_sq, sideSq_eq_one h] at this
            exact lt_irrefl _ this
        · rintro (hs | hs)
          · obtain ⟨i, u', hu'⟩ := mem_iUnion.1 hs
            have h' : sidePoint z u ∈ {q : E3 | ∃ v, q = sidePoint (c x.1) v} := by
              rcases eq_or_ne i x.1 with rfl | hne
              · exact ⟨u', ((hφ.1 x.1).2 hu').symm⟩
              · exact absurd (show φ i (sidePoint (c i) u') ∈ range (φ i) ∩ range (φ x.1) from
                  ⟨mem_range_self _, _, hu'.symm⟩) fun hh => (hφ.2.1 hne).le_bot hh
            obtain ⟨v, hv⟩ := h'
            exact hz2 (sidePoint_injective hz1 hv).1
          · have hmem : sidePoint z u ∈ {q : E3 | |q 2| = 1} :=
              preimage_boundaryTorus hφ x.1 ▸ hΓT hs
            rw [mem_ofPred_eq, sidePoint_two] at hmem
            refine hdis.le_bot ⟨hs, mem_iUnion.2 ⟨x.1, _, ⟨?_, ?_⟩, rfl⟩⟩
            · rw [sidePoint_two, hmem]
            · rw [sidePoint_sq, sideSq_eq_one hmem]
  rw [hset]
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  have hjoin : ∀ x, IsPreconnected (P ∪ H x) := fun x => by
    obtain ⟨R, hR1, hR⟩ := exists_radius_disjoint hφ hΓ hdis x.1
    set y₁ := φ x.1 (planePoint x.2 1 1)
    have hcl : y₁ ∈ closure P := by
      have hcont : Continuous fun ρ : ℝ => φ x.1 (planePoint x.2 ρ 1) :=
        (continuous_chart hφ x.1).comp
          ((continuous_planePoint x.2).comp (continuous_id.prodMk continuous_const))
      refine mem_closure_of_tendsto
        ((hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR1)]
        with ρ (hρ : 1 < ρ) (hρR : ρ < R)
      obtain ⟨hr, hz⟩ := planePoint_sq x.2 (zero_le_one.trans hρ.le) 1
      have habs : |planePoint x.2 ρ 1 2| = 1 := by rw [hz, abs_endHeight]
      refine ⟨⟨(Set.ext_iff.1 (preimage_boundaryTorus hφ x.1) _).2 habs,
        hR _ habs (hr.trans_lt hρR)⟩, fun h => ?_⟩
      have := ((mem_iUnion_image_iff hφ).1 h).2
      rw [hr] at this
      exact not_lt.2 this hρ
    have hy₁ : y₁ ∈ H x :=
      ⟨(endHeight x.2, 1), ⟨hIend x, mem_univ _⟩, by simp only [sidePoint_endHeight]; rfl⟩
    have hHx : IsPreconnected (H x) := by
      have hIc : IsPreconnected (I x) := by
        rcases x with ⟨i, b⟩
        cases b <;> simp [hI, isPreconnected_Ico, isPreconnected_Ioc]
      exact (hIc.prod isPreconnected_univ).image _
        (((continuous_chart hφ x.1).comp continuous_sidePoint).continuousOn)
    rw [show P ∪ H x = (P ∪ {y₁}) ∪ H x by
      rw [union_assoc, singleton_union, insert_eq_of_mem hy₁]]
    exact (hP.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hcl))).union y₁ (Or.inr rfl) hy₁ hHx
  refine ⟨⟨p₀, Or.inl hp₀⟩, isPreconnected_of_forall p₀ ?_⟩
  rintro y (hy | hy)
  · exact ⟨P, subset_union_left, hp₀, hy, hP.isPreconnected⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ⟨P ∪ H x, union_subset_union_right _ (subset_iUnion H x), Or.inl hp₀, Or.inr hx,
      hjoin x⟩

end FloerAnalysis.Surgery
