/-
The underlying surface of a graph clasper is a compact surface with boundary.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Coords
import Canon.Lemmas.Clasper.StackedTrees
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The surface of a graph clasper is a compact surface

A clasper is a compact surface embedded in the interior of a three-manifold.  In
`Clasper.GraphClasper` the surface is a set, the union of annuli, discs and bands.  In the plane of
a star chart an annulus or a disc with the bands at it is a star around the origin, given by a
positively homogeneous function, and such a star has charts in the half-plane.

## Main results

* `Checks.ClasperSurface.exists_half`: a star around the origin of the plane has charts in the
  half-plane.
* `Checks.ClasperSurface.nonempty_chartedSpace_carrier`: the underlying surface of a graph clasper
  is a compact surface with boundary in the interior of the manifold.
-/

open Set Complex Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.ClasperSurface

open _root_.Clasper

/-! ### Stars around the origin -/

/-- Where a continuous positively homogeneous function `m` of the plane is positive there are
coordinates in which `m` is a function of the real part. -/
theorem exists_radial {m : ℂ → ℝ} (hm : Continuous m)
    (hh : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, m (t * ζ) = t * m ζ) {ζ₀ : ℂ} (h0 : 0 < m ζ₀) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ e.source ∧
      ∀ ζ ∈ e.source, 0 < m ζ ∧ (e ζ).re = -Real.log (m ζ) := by
  have hne : ∀ ζ, 0 < m ζ → ζ ≠ 0 := fun ζ h e => by
    have := hh 0 le_rfl ζ
    rw [e] at h this
    simp only [ofReal_zero, zero_mul] at this
    linarith
  have hpos : ∀ ζ, 0 < m ζ → 0 < ‖ζ‖ := fun ζ h => norm_pos_iff.2 (hne ζ h)
  let R : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := fun ζ => (m ζ / ‖ζ‖ : ℝ) * ζ
      invFun := fun ξ => (‖ξ‖ / m ξ : ℝ) * ξ
      source := {ζ | 0 < m ζ}
      target := {ζ | 0 < m ζ}
      map_source' := fun ζ (h : 0 < m ζ) => by
        show 0 < m _
        rw [hh _ (by positivity)]
        have := hpos ζ h
        positivity
      map_target' := fun ζ (h : 0 < m ζ) => by
        show 0 < m _
        rw [hh _ (by positivity)]
        have := hpos ζ h
        positivity
      left_inv' := fun ζ (h : 0 < m ζ) => by
        have h1 := hpos ζ h
        have h2 : (m ζ / ‖ζ‖ : ℝ) ≠ 0 := by positivity
        rw [hh _ (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← mul_assoc, ← ofReal_mul]
        have : m ζ / ‖ζ‖ * ‖ζ‖ / (m ζ / ‖ζ‖ * m ζ) * (m ζ / ‖ζ‖) = 1 := by
          field_simp
        rw [this, ofReal_one, one_mul]
      right_inv' := fun ζ (h : 0 < m ζ) => by
        have h1 := hpos ζ h
        rw [hh _ (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← mul_assoc, ← ofReal_mul]
        have : ‖ζ‖ / m ζ * m ζ / (‖ζ‖ / m ζ * ‖ζ‖) * (‖ζ‖ / m ζ) = 1 := by
          field_simp
        rw [this, ofReal_one, one_mul]
      open_source := isOpen_lt continuous_const hm
      open_target := isOpen_lt continuous_const hm
      continuousOn_toFun := fun ζ (h : 0 < m ζ) => by
        refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_id)
        exact continuous_ofReal.continuousAt.comp
          (hm.continuousAt.div continuous_norm.continuousAt (hpos ζ h).ne')
      continuousOn_invFun := fun ζ (h : 0 < m ζ) => by
        refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_id)
        exact continuous_ofReal.continuousAt.comp
          (continuous_norm.continuousAt.div hm.continuousAt h.ne') }
  have hR : ∀ ζ, 0 < m ζ → ‖R ζ‖ = m ζ := fun ζ h => by
    have := hpos ζ h
    show ‖((m ζ / ‖ζ‖ : ℝ) : ℂ) * ζ‖ = m ζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hu : (‖ζ₀‖ / ζ₀ : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 (hpos _ h0).ne') (hne _ h0)
  refine ⟨R.trans ((Homeomorph.mulLeft₀ _ hu).toOpenPartialHomeomorph.trans
    (expOpenPartialHomeomorph.symm.trans (Homeomorph.neg ℂ).toOpenPartialHomeomorph)), ?_, ?_⟩
  · have h1 : (‖ζ₀‖ / ζ₀ : ℂ) * (((m ζ₀ / ‖ζ₀‖ : ℝ) : ℂ) * ζ₀) = (m ζ₀ : ℝ) := by
      have := ofReal_ne_zero.2 (hpos _ h0).ne'
      have := hne _ h0
      push_cast
      field_simp
    refine ⟨h0, ⟨mem_univ _, ?_, mem_univ _⟩⟩
    show (‖ζ₀‖ / ζ₀ : ℂ) * (((m ζ₀ / ‖ζ₀‖ : ℝ) : ℂ) * ζ₀) ∈ slitPlane
    rw [h1]
    exact ofReal_mem_slitPlane.2 h0
  · rintro ζ ⟨h1 : 0 < m ζ, -⟩
    refine ⟨h1, ?_⟩
    show (-log ((‖ζ₀‖ / ζ₀ : ℂ) * R ζ)).re = _
    rw [neg_re, log_re, norm_mul, hR ζ h1, norm_div, Complex.norm_real, norm_norm,
      div_self (hpos _ h0).ne', one_mul]

/-- **A star around the origin has a chart in the half-plane** at each of its points. -/
theorem exists_half {m : ℂ → ℝ} (hm : Continuous m)
    (hh : ∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, m (t * ζ) = t * m ζ) {ζ₀ : ℂ} (h0 : m ζ₀ ≤ 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ e.source ∧ ∀ ζ ∈ e.source, m ζ ≤ 1 ↔ 0 ≤ (e ζ).re := by
  rcases h0.lt_or_eq with h | h
  · refine ⟨(Homeomorph.addRight (1 - ζ₀)).toOpenPartialHomeomorph.restrOpen
      ({ζ | m ζ < 1} ∩ ball ζ₀ 1) ((isOpen_lt hm continuous_const).inter isOpen_ball),
      ⟨mem_univ _, h, mem_ball_self one_pos⟩, ?_⟩
    rintro ζ ⟨-, h1, h2⟩
    refine iff_of_true (le_of_lt h1) ?_
    show 0 ≤ (ζ + (1 - ζ₀)).re
    rw [mem_ball, dist_eq] at h2
    have := (abs_lt.1 ((abs_re_le_norm (ζ - ζ₀)).trans_lt h2)).1
    simp only [sub_re] at this
    simp only [add_re, sub_re, one_re]
    linarith
  · obtain ⟨e, h1, h2⟩ := exists_radial hm hh (ζ₀ := ζ₀) (by rw [h]; exact one_pos)
    refine ⟨e, h1, fun ζ hζ => ?_⟩
    obtain ⟨h3, h4⟩ := h2 ζ hζ
    rw [h4, Left.nonneg_neg_iff, Real.log_nonpos_iff h3.le]

/-! ### The standard stars -/

variable {nl nd nn : ℕ}

/-- In a band at one slot the coordinates towards the other slots are small. -/
theorem slotCoord_lt_two {j k : Fin 3} (hj : j ≠ k) {ζ : ℂ} (h1 : 2 ≤ slotCoord k ζ)
    (h2 : |slotSide k ζ| ≤ 21 / 10) : slotCoord j ζ < 2 := by
  have h := slotCoord_other k (slotCoord k ζ) (slotSide k ζ) hj
  rw [slotDir_mul_coords] at h
  have h3 := (abs_le.1 h.le).2
  nlinarith [mul_le_mul sqrt_three_bounds.2.le h2 (abs_nonneg _) (by norm_num)]

/-- The point `ζ` of the plane lies over a band at the constituent `c`, or beyond it. -/
def OverBand (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (ζ : ℂ) : Prop :=
  ∃ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, endConstituent x = c ∧ 2 ≤ slotCoord (endSlot x) ζ ∧
    |slotSide (endSlot x) ζ| ≤ 21 / 10

/-- The disc with the bands at a constituent has charts in the half-plane. -/
theorem exists_half_disc (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {ζ₀ : ℂ}
    (h₀ : ζ₀ ∈ discPlane ∨ OverBand c ζ₀) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ e.source ∧
      ∀ ζ ∈ e.source, ζ ∈ discPlane ∨ OverBand c ζ ↔ 0 ≤ (e ζ).re := by
  have hside : ∀ k ζ, ζ ∈ discPlane → 2 ≤ slotCoord k ζ → |slotSide k ζ| ≤ 21 / 10 := by
    intro k ζ hζ h2
    have h3 := sq_slotCoord_add_sq_slotSide k ζ
    exact abs_le_of_sq_le_sq (by nlinarith [hζ.1, norm_nonneg ζ]) (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, j ≠ k → slotCoord j ζ₀ < 2 := by
    by_cases h : ∃ k, 2 ≤ slotCoord k ζ₀ ∧ |slotSide k ζ₀| ≤ 21 / 10
    · obtain ⟨k, h1, h2⟩ := h
      exact ⟨k, fun j hj => slotCoord_lt_two hj h1 h2⟩
    · rcases h₀ with h₀ | ⟨x, -, hx⟩
      · exact ⟨0, fun j _ => not_le.1 fun h1 => h ⟨j, h1, hside j _ h₀ h1⟩⟩
      · exact absurd ⟨_, hx⟩ h
  have hopen : IsOpen {ζ : ℂ | ∀ j, j ≠ k → slotCoord j ζ < 2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (slotCoord j).continuous continuous_const
  have hmul : ∀ (f : ℂ →L[ℝ] ℝ) (t : ℝ) (ζ : ℂ), f (t * ζ) = t * f ζ := fun f t ζ => by
    rw [← real_smul, map_smul, smul_eq_mul]
  suffices ∃ m : ℂ → ℝ, Continuous m ∧ (∀ t : ℝ, 0 ≤ t → ∀ ζ : ℂ, m (t * ζ) = t * m ζ) ∧
      ∀ ζ, (∀ j, j ≠ k → slotCoord j ζ < 2) → (ζ ∈ discPlane ∨ OverBand c ζ ↔ m ζ ≤ 1) by
    obtain ⟨m, hm, hh, hiff⟩ := this
    obtain ⟨e, h1, h2⟩ := exists_half hm hh ((hiff ζ₀ hk).1 h₀)
    exact ⟨e.restrOpen _ hopen, ⟨h1, hk⟩, fun ζ hζ => (hiff ζ hζ.2).trans (h2 ζ hζ.1)⟩
  by_cases hb : ∃ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, endConstituent x = c ∧ endSlot x = k
  · obtain ⟨x, hxc, rfl⟩ := hb
    refine ⟨fun ζ => min (‖ζ‖ / (29 / 10))
      (max (|slotSide (endSlot x) ζ| / (21 / 10)) (-slotCoord (endSlot x) ζ)), by fun_prop,
      fun t ht ζ => ?_, fun ζ hζ => ?_⟩
    · simp only
      rw [hmul, hmul, norm_mul, Complex.norm_real, abs_mul, Real.norm_eq_abs, abs_of_nonneg ht,
        mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
      ring_nf
    · have hs := sq_slotCoord_add_sq_slotSide (endSlot x) ζ
      rw [min_le_iff, max_le_iff, div_le_one (by norm_num), div_le_one (by norm_num)]
      constructor
      · rintro (h | ⟨y, -, h1, h2⟩)
        · exact Or.inl h.1
        · have : endSlot y = endSlot x := by
            by_contra h
            linarith [hζ _ h]
          rw [this] at h1 h2
          exact Or.inr ⟨h2, by linarith⟩
      · intro h
        rcases le_or_gt 2 (slotCoord (endSlot x) ζ) with h2 | h2
        · refine Or.inr ⟨x, hxc, h2, ?_⟩
          rcases h with h | h
          · exact abs_le_of_sq_le_sq (by nlinarith [norm_nonneg ζ]) (by norm_num)
          · exact h.1
        · refine Or.inl ⟨?_, fun j => ?_⟩
          · rcases h with h | ⟨h, h'⟩
            · exact h
            · have h3 := abs_le.1 h
              nlinarith [norm_nonneg ζ]
          · by_cases hj : j = endSlot x
            · rw [hj]
              exact h2.le
            · exact (hζ j hj).le
  · refine ⟨fun ζ => max (‖ζ‖ / (29 / 10)) (slotCoord k ζ / 2), by fun_prop,
      fun t ht ζ => ?_, fun ζ hζ => ?_⟩
    · simp only
      rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
        mul_max_of_nonneg _ _ ht]
      ring_nf
    · rw [max_le_iff, div_le_one (by norm_num), div_le_one (by norm_num)]
      constructor
      · rintro (h | ⟨y, hy, h1, -⟩)
        · exact ⟨h.1, h.2 k⟩
        · have : endSlot y = k := by
            by_contra h
            linarith [hζ _ h]
          exact absurd ⟨y, hy, this⟩ hb
      · rintro ⟨h1, h2⟩
        refine Or.inl ⟨h1, fun j => ?_⟩
        by_cases hj : j = k
        · rwa [hj]
        · exact (hζ j hj).le

/-- The standard piece with the bands at a constituent has charts in the half-plane. -/
theorem exists_half_piece (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {ζ₀ : ℂ}
    (h₀ : ζ₀ ∈ piecePlane c ∨ OverBand c ζ₀) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ e.source ∧
      ∀ ζ ∈ e.source, ζ ∈ piecePlane c ∨ OverBand c ζ ↔ 0 ≤ (e ζ).re := by
  rcases c with l | d | v
  · have hband : ∀ ζ, OverBand (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) ζ → 1 / 2 < ‖ζ‖ := by
      rintro ζ ⟨x, -, h, -⟩
      linarith [(le_abs_self _).trans (abs_slotCoord_le (endSlot x) ζ)]
    have hmem : ∀ ζ : ℂ, ζ ∈ piecePlane (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) ↔
        ζ ∈ discPlane ∧ 1 / 2 ≤ ‖ζ‖ := fun ζ => by
      simp [piecePlane]
    have hn : 1 / 2 ≤ ‖ζ₀‖ := h₀.elim (fun h => ((hmem _).1 h).2) fun h => (hband _ h).le
    rcases hn.lt_or_eq with h | h
    · obtain ⟨e, h1, h2⟩ := exists_half_disc (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn)
        (h₀.imp_left fun h => ((hmem _).1 h).1)
      refine ⟨e.restrOpen {ζ | 1 / 2 < ‖ζ‖} (isOpen_lt continuous_const continuous_norm),
        ⟨h1, h⟩, fun ζ hζ => ?_⟩
      rw [hmem, and_iff_left (le_of_lt hζ.2)]
      exact h2 ζ hζ.1
    · obtain ⟨e, h1, h2⟩ := exists_radial (m := fun ζ => 2 * ‖ζ‖) (by fun_prop)
        (fun t ht ζ => by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
          ring) (ζ₀ := ζ₀) (by
          simp only [← h]
          norm_num)
      refine ⟨(e.restrOpen (ball 0 1) isOpen_ball).trans
        (Homeomorph.neg ℂ).toOpenPartialHomeomorph, ⟨⟨h1, ?_⟩, mem_univ _⟩, ?_⟩
      · rw [mem_ball_zero_iff, ← h]
        norm_num
      · rintro ζ ⟨⟨h3, h4⟩, -⟩
        rw [mem_ball_zero_iff] at h4
        obtain ⟨h5, h6⟩ := h2 ζ h3
        show _ ↔ 0 ≤ (-(e ζ)).re
        rw [neg_re, h6, neg_neg, Real.log_nonneg_iff h5]
        constructor
        · intro h7
          linarith [h7.elim (fun h => ((hmem _).1 h).2) fun h => (hband _ h).le]
        · intro h7
          refine Or.inl ((hmem ζ).2 ⟨⟨by linarith, fun k => ?_⟩, by linarith⟩)
          linarith [(le_abs_self _).trans (abs_slotCoord_le k ζ)]
  all_goals exact exists_half_disc _ h₀

/-! ### Charts of a subset of the manifold -/

variable {M : Type*} [TopologicalSpace M]

/-- Let the part of `S` in the image of an open embedding of an open subset of `ℝ × ℂ` lie over the
subset `T` of the plane.  A chart of `T` in the half-plane gives one of `S`. -/
theorem exists_chart {S : Set M} {D : Set (ℝ × ℂ)} (hD : IsOpen D) {f : ℝ × ℂ → M}
    (hf : ContinuousOn f D) (hi : InjOn f D) (ho : ∀ U ⊆ D, IsOpen U → IsOpen (f '' U))
    {T : Set ℂ} (hT : ∀ p ∈ D, f p ∈ S ↔ p.1 = 0 ∧ p.2 ∈ T) {ζ₀ : ℂ}
    (he : ∃ e : OpenPartialHomeomorph ℂ ℂ, ζ₀ ∈ e.source ∧ ∀ ζ ∈ e.source, ζ ∈ T ↔ 0 ≤ (e ζ).re)
    (h₀ : ((0 : ℝ), ζ₀) ∈ D) {x : S} (hx : f (0, ζ₀) = x) :
    ∃ φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ φ.source := by
  obtain ⟨e, he₀, he⟩ := he
  let j : EuclideanHalfSpace 2 → ℂ := fun w => Complex.orthonormalBasisOneI.repr.symm w.1
  have hj : Topology.IsEmbedding j :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp .subtypeVal
  have hjre : ∀ w, 0 ≤ (j w).re := fun w => by
    simpa [j, Complex.orthonormalBasisOneI_repr_symm_apply] using w.2
  have hjs : ∀ z : ℂ, 0 ≤ z.re → ∃ w, j w = z := fun z hz =>
    ⟨⟨Complex.orthonormalBasisOneI.repr z, by
      simpa [Complex.orthonormalBasisOneI_repr_apply] using hz⟩, by simp [j]⟩
  have hD' : IsOpen {ζ : ℂ | ((0 : ℝ), ζ) ∈ D} := hD.preimage (by fun_prop)
  let V : Set (EuclideanHalfSpace 2) := {w | j w ∈ e.target ∧ ((0 : ℝ), e.symm (j w)) ∈ D}
  have hV : IsOpen V := (e.symm.isOpen_inter_preimage hD').preimage hj.continuous
  let φ : V → S := fun w => ⟨f (0, e.symm (j w)), (hT _ w.2.2).2
    ⟨rfl, (he _ (e.map_target w.2.1)).2 (by
      rw [e.right_inv w.2.1]
      exact hjre _)⟩⟩
  have hc : Continuous φ := by
    refine Continuous.subtype_mk (hf.comp_continuous (continuous_const.prodMk ?_) fun w => w.2.2) _
    exact e.continuousOn_symm.comp_continuous (hj.continuous.comp continuous_subtype_val)
      fun w => w.2.1
  have hinj : Function.Injective φ := fun w w' h => by
    have h1 := congrArg Prod.snd (hi w.2.2 w'.2.2 (congrArg Subtype.val h))
    exact Subtype.ext (hj.injective (e.symm.injOn w.2.1 w'.2.1 h1))
  have hopen : IsOpenMap φ := by
    intro W hW
    obtain ⟨W₁, hW₁, rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨W₂, hW₂, rfl⟩ := hj.isOpen_iff.1 hW₁
    have hU : IsOpen (D ∩ Prod.snd ⁻¹' (e.source ∩ e ⁻¹' W₂)) :=
      hD.inter ((e.isOpen_inter_preimage hW₂).preimage continuous_snd)
    convert (ho _ inter_subset_left hU).preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, ⟨w.2.2, e.map_target w.2.1, ?_⟩, rfl⟩
      show e (e.symm (j w)) ∈ W₂
      rw [e.right_inv w.2.1]
      exact hw
    · rintro ⟨p, ⟨hp, hps, hpW⟩, hpy⟩
      obtain ⟨h1, h2⟩ := (hT p hp).1 (hpy ▸ y.2)
      obtain ⟨w, hw⟩ := hjs _ ((he _ hps).1 h2)
      have hp' : ((0 : ℝ), e.symm (j w)) = p := by
        rw [hw, e.left_inv hps, ← h1]
      exact ⟨⟨w, hw ▸ e.map_source hps, hp' ▸ hp⟩, by simpa [hw] using hpW,
        Subtype.ext ((congrArg f hp').trans hpy)⟩
  have hemb : Topology.IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hc hinj hopen
  obtain ⟨w, hw⟩ := hjs _ ((he _ he₀).1 ((hT _ h₀).1 (hx ▸ x.2)).2)
  have hw' : e.symm (j w) = ζ₀ := by rw [hw, e.left_inv he₀]
  let w₀ : V := ⟨w, hw ▸ e.map_source he₀, hw'.symm ▸ h₀⟩
  have : Nonempty V := ⟨w₀⟩
  refine ⟨(hemb.toOpenPartialHomeomorph φ).symm.trans
    (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), ?_⟩
  have hmem : x = φ w₀ := Subtype.ext (by
    rw [← hx]
    exact congrArg (fun z => f (0, z)) hw'.symm)
  rw [hmem]
  simp

/-! ### The surface in the star charts -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {γ : Set M} {ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [TopologicalSpace M] in
/-- The surface consists of the pieces of the constituents and the edges. -/
theorem mem_surface_iff {z : M} :
    z ∈ (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e ↔
      (∃ c, z ∈ atlasPiece leaf diskLeaf node c) ∨ ∃ e, z ∈ edge e := by
  simp [atlasPiece, or_assoc]

/-- Short of the middles of the bands the surface lies over the standard pieces and the bands. -/
theorem chart_mem_surface_iff (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ coreDomain c) :
    χ c p ∈ (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e ↔
      p.1 = 0 ∧ (p.2 ∈ piecePlane c ∨ OverBand c p.2) := by
  simp only [mem_surface_iff, h.chart_mem_piece_iff hp, h.chart_mem_edge_iff hp.1, exists_eq_left]
  rw [and_or_left]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, x, rfl, rfl, z, ⟨h1, h2⟩, rfl⟩
    refine ⟨rfl, x, rfl, ?_, ?_⟩
    · rw [slotCoord_slotRot_bandShift]
      linarith [(abs_le.1 h1).1]
    · show |slotSide _ (slotDir _ * (z + 13 / 5))| ≤ 21 / 10
      rw [slotSide_mul_self]
      simpa using h2
  · rintro ⟨h0, x, rfl, h1, h2⟩
    have h3 := hp.2 (endSlot x)
    refine ⟨_, x, rfl, rfl, (slotCoord (endSlot x) p.2 - 13 / 5 : ℝ) +
      slotSide (endSlot x) p.2 * Complex.I, ⟨?_, ?_⟩, Prod.ext h0 ?_⟩
    · simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, abs_le]
      constructor <;> linarith
    · simpa using h2
    · conv_lhs => rw [← slotDir_mul_coords (endSlot x) p.2]
      show _ = slotDir (endSlot x) * (_ + 13 / 5)
      congr 1
      push_cast
      ring

/-- Between the ends of a band the surface is the band. -/
theorem bandChart_mem_surface_iff (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {b : ℝ × ℂ} (hb : b ∈ bandBox) (hb' : |b.2.re| < 3 / 5) :
    bandChart χ x b ∈ (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e ↔
      b.1 = 0 ∧ |b.2.im| ≤ 21 / 10 := by
  rw [mem_surface_iff]
  constructor
  · rintro (⟨c, hc⟩ | ⟨e, he⟩)
    · exfalso
      rw [h.piece_eq] at hc
      obtain ⟨p, hp, hpe⟩ := hc
      have h2 : ∀ k, slotCoord k p.2 ≤ 2 := (piecePlane_subset c ((mem_stdPiece_iff c p).1 hp).2).2
      obtain ⟨h3, h4⟩ := abs_lt.1 hb'
      rcases h.chart_eq_bandChart x hb (stdPiece_subset_chartDomain c hp) hpe with
        ⟨-, rfl⟩ | ⟨y, -, -, -, rfl⟩
      · have := h2 (endSlot x)
        rw [slotCoord_slotRot_bandShift] at this
        linarith
      · have := h2 (endSlot y)
        rw [slotCoord_slotRot_bandShift, bandSwap_re] at this
        linarith
    · obtain ⟨y, hy, -, z, hz, hyz⟩ :=
        (h.chart_mem_edge_iff (slotRot_bandShift_mem_chartDomain x hb) e).1 he
      have hk := slot_eq_of_slotRot_eq ((bandShift_mem_stdOverlap_iff b).2 hb)
        ((bandShift_mem_stdOverlap_iff _).2 (mem_bandBox_of_mem_bandPlane hz)) hyz
      rw [← hk] at hyz
      rw [bandShift_injective (slotRot_injective _ hyz)]
      exact ⟨rfl, hz.2⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨(ends x).1, ?_⟩
    rw [h.edge_eq x]
    exact mem_image_of_mem _ ⟨h1, hb'.le, h2⟩

/-- Every point of the surface of an atlas has a chart of the surface in the half-plane. -/
theorem exists_surface_chart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (z : ↥((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)) :
    ∃ φ : OpenPartialHomeomorph _ (EuclideanHalfSpace 2), z ∈ φ.source := by
  have hcore : ∀ c, ∀ p ∈ coreDomain c, χ c p = z → ∃ φ : OpenPartialHomeomorph
      ↥((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) (EuclideanHalfSpace 2),
      z ∈ φ.source := by
    rintro c ⟨a, ζ⟩ hp hz
    obtain ⟨ha, hζ⟩ := (chart_mem_surface_iff h hp).1 (hz ▸ z.2)
    simp only at ha hζ
    subst ha
    exact exists_chart (isOpen_coreDomain c) ((h.1 c).continuousOn.mono (coreDomain_subset c))
      (h.injOn_coreDomain c) (fun U hU hU' => h.isOpen_image c hU' (hU.trans (coreDomain_subset c)))
      (fun p hp => chart_mem_surface_iff h hp) (exists_half_piece c hζ) hp hz
  obtain ⟨c, hc⟩ | ⟨e, he⟩ := mem_surface_iff.1 z.2
  · rw [h.piece_eq] at hc
    obtain ⟨⟨a, ζ⟩, hp, hpz⟩ := hc
    obtain ⟨ha, hζ⟩ := (mem_stdPiece_iff c _).1 hp
    simp only at ha hζ
    subst ha
    exact hcore c _ (mk_zero_mem_coreDomain hζ) hpz
  · obtain ⟨x, rfl⟩ : ∃ x, (ends x).1 = e := ⟨ends.symm (e, false), by simp⟩
    rw [h.edge_eq x] at he
    obtain ⟨⟨a, ζ⟩, ⟨ha, hζ⟩, hz⟩ := he
    simp only at ha hζ
    subst ha
    have hb := mem_bandBox_of_mem_bandPlane hζ
    rcases lt_trichotomy ζ.re 0 with hre | hre | hre
    · exact hcore _ _ ((slotRot_bandShift_mem_coreDomain_iff x hb).2 hre) hz
    · have hcont : Continuous fun b => slotRot (endSlot x) (bandShift b) :=
        (contDiff_slotRot _).continuous.comp contDiff_bandShift.continuous
      refine exists_chart (D := bandBox ∩ {b | |b.2.re| < 3 / 5}) (T := {ζ | |ζ.im| ≤ 21 / 10})
        (isOpen_bandBox.inter (isOpen_lt (by fun_prop) continuous_const)) (f := bandChart χ x)
        ((h.1 _).continuousOn.comp hcont.continuousOn fun b hb =>
          slotRot_bandShift_mem_chartDomain x hb.1)
        ((h.injOn_bandChart x).mono inter_subset_left) (fun U hU hU' => ?_)
        (fun b hb => bandChart_mem_surface_iff h x hb.1 hb.2) ?_ ⟨hb, by simp [hre]⟩ hz
      · have h1 : IsOpen (bandShift '' U) :=
          ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (13 / 5 : ℂ))).isOpenMap U hU'
        have h2 := h.isOpen_image (endConstituent x) (isOpen_slotRot_image (endSlot x) h1) (by
          rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          exact slotRot_bandShift_mem_chartDomain x (hU hb).1)
        rwa [image_image, image_image] at h2
      · obtain ⟨e, h1, h2⟩ := exists_half (m := fun ζ => |ζ.im| / (21 / 10)) (by fun_prop)
          (fun t ht ζ => by
            simp only [im_ofReal_mul, abs_mul, abs_of_nonneg ht]
            ring) (ζ₀ := ζ) ((div_le_one (by norm_num)).2 hζ.2)
        exact ⟨e, h1, fun ζ hζ => (div_le_one (by norm_num)).symm.trans (h2 ζ hζ)⟩
    · set y := ends.symm ((ends x).1, !(ends x).2) with hy
      have hey : ends y = ((ends x).1, !(ends x).2) := ends.apply_symm_apply _
      have hne : x ≠ y := fun hxy => by
        have := congrArg Prod.snd ((congrArg ends hxy).trans hey)
        simp at this
      rw [h.bandChart_bandSwap hne (by rw [hey]) hb] at hz
      exact hcore _ _ ((slotRot_bandShift_mem_coreDomain_iff y (bandSwap_mem_bandBox _ hb)).2
        (by rw [bandSwap_re]; simpa using hre)) hz

/-- **The underlying surface of a graph clasper is a compact surface with boundary** in the interior
of the manifold: each of its points has a neighbourhood in it that is homeomorphic to an open subset
of the closed half-plane. -/
theorem nonempty_chartedSpace_carrier (G : GraphClasper o γ) :
    IsCompact G.carrier ∧ G.carrier ⊆ I.interior M ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) G.carrier) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  refine ⟨G.isCompact_carrier, fun z hz => ?_, ?_⟩
  · have hc : G.carrier = ⋃ c, χ c '' stdStar c := h.iUnion_image_stdStar.symm
    rw [hc] at hz
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
    exact (h.2.1 c p (stdStar_subset_chartDomain c hp)).1
  · choose φ hφ using fun z : G.carrier => exists_surface_chart h z
    exact ⟨⟨range φ, φ, hφ, mem_range_self⟩⟩

end Checks.ClasperSurface
