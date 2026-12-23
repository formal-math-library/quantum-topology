import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandTangent

/-!
# Fields of projections of banded families

A banded family has a banded field of projections, in bands a fixed multiple as wide.  The
projections onto the normals have the supports and symmetries; they are corrected stratum by
stratum, from the deepest to the shallowest, and for each stratum band after band, by the lift of
what is missing from the field of the deeper stratum, cut off outside the band.

## Main results

* `StrataCoords.exists_bandedField`: the banded field.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : Set (V → V)} {D : Set (E × V)} {w ε : E × V → ℝ}

/-- A projection plus a map with values in its kernel which kills the kernel is a projection with
that kernel. -/
theorem isIdempotentElem_add {F Δ : E →L[ℝ] E} {T : Submodule ℝ E} (hi : IsIdempotentElem F)
    (hk : LinearMap.ker F.toLinearMap = T) (hmem : ∀ v, Δ v ∈ T) (hkill : ∀ t ∈ T, Δ t = 0) :
    IsIdempotentElem (F + Δ) ∧ LinearMap.ker (F + Δ).toLinearMap = T := by
  subst hk
  have hidem : ∀ v, F (F v) = F v := fun v ↦ DFunLike.congr_fun hi.eq v
  have hsub : ∀ v, Δ (F v) = Δ v := fun v ↦ by
    have := hkill (v - F v) (by simp [hidem v])
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_⟩
  · show F (F v + Δ v) + Δ (F v + Δ v) = F v + Δ v
    rw [map_add, map_add, show F (Δ v) = 0 from hmem v, hkill _ (hmem v), hidem, hsub, add_zero,
      add_zero]
  · have hv' : F v + Δ v = 0 := hv
    have := congrArg F hv'
    rwa [map_add, hidem, show F (Δ v) = 0 from hmem v, add_zero, map_zero] at this
  · show F v + Δ v = 0
    rw [show F v = 0 from hv, hkill v hv, add_zero]

namespace StrataCoords

variable {k : ℕ} (B : StrataCoords E k) {S : Fin (k + 1) → Set (E × V)}
  {d : Fin (k + 1) → ℕ}

/-- The cut-off of a band: one within half the width, zero outside three quarters of it. -/
noncomputable def cutoff (i : Fin k) (w : E × V → ℝ) (q : E × V) : ℝ :=
  Real.smoothTransition ((9 / 16 * w q ^ 2 - B.radial i q.1 ^ 2) / (5 / 16 * w q ^ 2))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Within half the width the cut-off is one. -/
theorem cutoff_eq_one {i : Fin k} {q : E × V} (hw : 0 < w q)
    (h : |B.radial i q.1| < w q / 2) : B.cutoff i w q = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
  nlinarith [sq_abs (B.radial i q.1), abs_nonneg (B.radial i q.1)]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Outside three quarters of the width the cut-off is zero. -/
theorem cutoff_eq_zero {i : Fin k} {q : E × V} (hw : 0 < w q)
    (h : 3 / 4 * w q ≤ |B.radial i q.1|) : B.cutoff i w q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith [sq_abs (B.radial i q.1), abs_nonneg (B.radial i q.1)]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The cut-off vanishes or the point is in the band. -/
theorem cutoff_eq_zero_or (i : Fin k) {q : E × V} (hw : 0 < w q) :
    B.cutoff i w q = 0 ∨ |B.radial i q.1| < w q := by
  by_cases h : |B.radial i q.1| < w q
  · exact Or.inr h
  · exact Or.inl (B.cutoff_eq_zero hw (by push Not at h; linarith))

/-- The cut-off is controlled. -/
theorem isControlled_cutoff (i : Fin k) (hw : B.IsWidthOn D w) (hψ : IsControlled Γ w D) :
    IsControlled Γ (B.cutoff i w) D := by
  refine ((IsControlled.of_contDiff (g := B.radial i) (B.radial i).contDiff).prodMk
    hψ).comp_contDiffOn hw.isOpen
    (g := fun x : ℝ × ℝ ↦
      Real.smoothTransition ((9 / 16 * x.2 ^ 2 - x.1 ^ 2) / (5 / 16 * x.2 ^ 2)))
    (U := {x | 0 < x.2}) (isOpen_lt continuous_const continuous_snd) ?_ fun q hq ↦ hw.pos q hq
  refine Real.smoothTransition.contDiff.comp_contDiffOn (.div ?_ ?_ fun x hx ↦ ?_)
  · exact ((contDiff_const.mul (contDiff_snd.pow 2)).sub (contDiff_fst.pow 2)).contDiffOn
  · exact (contDiff_const.mul (contDiff_snd.pow 2)).contDiffOn
  · have : 0 < x.2 := hx
    positivity

/-- A field of projections along one stratum with its support and symmetries, without radial
component and constant along the radial lines in the bands of width `w`, and in the bands of the
codimensions up to `n` over the fields `C` of the deeper strata. -/
structure IsLevel (Γ : Set (V → V)) (S : Fin (k + 1) → Set (E × V)) (w : E × V → ℝ)
    (C : Fin (k + 1) → E × V → E →L[ℝ] E) (j : Fin (k + 1)) (n : ℕ) (F : E × V → E →L[ℝ] E)
    (W : Set (E × V)) : Prop where
  field : IsProjectionField Γ (S j) F W
  support : ∀ q ∈ S j, ∀ v, F q (v - B.proj j v) = v - B.proj j v ∧
    B.proj j (F q (B.proj j v)) = F q (B.proj j v)
  flip : ∀ i : Fin k, j ≤ i.castSucc → ∀ q ∈ S j, ∀ v,
    F (B.flip i q.1, q.2) (B.flip i v) = B.flip i (F q v)
  radial_eq_zero : ∀ i : Fin k, j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ v, B.radial i (F q v) = 0
  slide : ∀ i : Fin k, j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ a : ℝ, |a| < w q → F (B.slide i a q.1, q.2) = F q
  proj : ∀ i : Fin k, (i : ℕ) < n → j ≤ i.castSucc → ∀ q ∈ S j,
    |B.radial i q.1| < w q → ∀ v,
      B.proj i.succ (F q v) = C i.succ (B.proj i.succ q.1, q.2) (B.proj i.succ v)

variable {C : Fin (k + 1) → E × V → E →L[ℝ] E} {j : Fin (k + 1)} {n : ℕ}
  {F : E × V → E →L[ℝ] E} {W : Set (E × V)}

namespace IsLevel

variable {B}

/-- A field in bands is one in narrower bands. -/
theorem mono {w' : E × V → ℝ} (h : B.IsLevel Γ S w C j n F W)
    (hle : ∀ q ∈ S j, w' q ≤ w q) : B.IsLevel Γ S w' C j n F W where
  field := h.field
  support := h.support
  flip := h.flip
  radial_eq_zero i hi q hq hr := h.radial_eq_zero i hi q hq (hr.trans_le (hle q hq))
  slide i hi q hq hr a ha :=
    h.slide i hi q hq (hr.trans_le (hle q hq)) a (ha.trans_le (hle q hq))
  proj i hn hi q hq hr := h.proj i hn hi q hq (hr.trans_le (hle q hq))

/-- The fields of the deeper strata alone enter. -/
theorem congr_deeper {C' : Fin (k + 1) → E × V → E →L[ℝ] E} (h : B.IsLevel Γ S w C j n F W)
    (he : ∀ i, j < i → C' i = C i) : B.IsLevel Γ S w C' j n F W where
  field := h.field
  support := h.support
  flip := h.flip
  radial_eq_zero := h.radial_eq_zero
  slide := h.slide
  proj i hn hi q hq hr v := by
    rw [he i.succ (lt_of_le_of_lt hi i.castSucc_lt_succ)]
    exact h.proj i hn hi q hq hr v

/-- The field commutes with every reflection. -/
theorem flip_all (h : B.IsLevel Γ S w C j n F W) (hsupp : ∀ q ∈ S j, B.proj j q.1 = q.1)
    (i : Fin k) {q : E × V} (hq : q ∈ S j) (v : E) :
    F (B.flip i q.1, q.2) (B.flip i v) = B.flip i (F q v) := by
  by_cases hji : j ≤ i.castSucc
  · exact h.flip i hji q hq v
  · have hfix : ∀ x, B.flip i (B.proj j x) = B.proj j x := B.flip_proj_of_not_le hji
    have hp : B.proj j (B.flip i v) = B.proj j v := by rw [B.proj_flip, hfix]
    have hq1 : B.flip i q.1 = q.1 := by rw [← hsupp q hq, hfix]
    obtain ⟨h1, -⟩ := h.support q hq (B.flip i v)
    obtain ⟨h2, h3⟩ := h.support q hq v
    rw [hp] at h1
    rw [hq1, ← sub_add_cancel (B.flip i v) (B.proj j v), map_add, h1]
    conv_rhs => rw [← sub_add_cancel v (B.proj j v), map_add, h2, ← h3, map_add, hfix, h3,
      map_sub, hfix]

end IsLevel

/-- The image in a deeper stratum of a point in coordinates. -/
abbrev projPoint (i : Fin k) (q : E × V) : E × V :=
  (B.proj i.succ q.1, q.2)

/-- What is missing from the field of the deeper stratum, lifted along the projection. -/
noncomputable def correction (N : Fin (k + 1) → E × V → E →L[ℝ] E) (i : Fin k)
    (C : Fin (k + 1) → E × V → E →L[ℝ] E) (j : Fin (k + 1)) (F : E × V → E →L[ℝ] E)
    (q : E × V) : E →L[ℝ] E :=
  (lift (B.proj i.succ) (N j q) (N i.succ (B.projPoint i q))).comp
    ((C i.succ (B.projPoint i q)).comp (B.proj i.succ) - (B.proj i.succ).comp (F q))

/-- The field corrected in a band. -/
noncomputable def corrected (N : Fin (k + 1) → E × V → E →L[ℝ] E) (i : Fin k)
    (C : Fin (k + 1) → E × V → E →L[ℝ] E) (w : E × V → ℝ) (j : Fin (k + 1))
    (F : E × V → E →L[ℝ] E) (q : E × V) : E →L[ℝ] E :=
  F q + B.cutoff i w q • B.correction N i C j F q

variable [FiniteDimensional ℝ E] {N : Fin (k + 1) → E × V → E →L[ℝ] E}
  {W₀ WC : Fin (k + 1) → Set (E × V)}

/-- The corrected field is a controlled field on an open set around the stratum. -/
theorem exists_isControlled_corrected (h : B.IsBandedStrata d S D ε)
    (hG : IsSmoothAlong d S D ε Γ)
    (hN : ∀ j, IsProjectionField Γ (S j) (N j) (W₀ j) ∧
      ∀ q ∈ S j, IsNormalProj B.form (tangent (S j) q) (N j q))
    {i : Fin k} (hji : j ≤ i.castSucc) (hw : B.IsWidthOn D w) (hwψ : IsControlled Γ w D)
    (hwε : ∀ q ∈ D, w q ≤ ε q)
    (hC : IsProjectionField Γ (S i.succ) (C i.succ) (WC i.succ))
    (hF : IsProjectionField Γ (S j) F W) :
    ∃ U, IsOpen U ∧ S j ⊆ U ∧ IsControlled Γ (B.corrected N i C w j F) U := by
  set P := B.proj i.succ
  set π : E × V → E × V := B.projPoint i
  have hπ : Continuous π := by fun_prop
  have hA : IsOpen D := hw.isOpen
  set Uo : Set (E × V) := W ∩ (D ∩
    (fun q : E × V ↦ |B.radial i q.1| - 3 / 4 * w q) ⁻¹' Ioi 0)
  set A : Set (E × V) :=
    W ∩ W₀ j ∩ D ∩ π ⁻¹' (WC i.succ ∩ W₀ i.succ)
  have hAo : IsOpen A := ((hF.isOpen.inter (hN j).1.isOpen).inter hA).inter
    ((hC.isOpen.inter (hN i.succ).1.isOpen).preimage hπ)
  have hidc : IsControlled Γ (fun q : E × V ↦ P q.1) A := IsControlled.of_contDiff P.contDiff
  have hpair : IsControlled Γ (fun q ↦ (N j q, N i.succ (π q))) A :=
    ((hN j).1.controlled.mono fun q hq ↦ hq.1.1.2).prodMk
      ((hN i.succ).1.controlled.comp hidc hAo (hN i.succ).1.isOpen fun q hq ↦ hq.2.2)
  set Ui : Set (E × V) := A ∩ (fun q ↦ (N j q, N i.succ (π q))) ⁻¹' liftDomain P
  have hUi : IsOpen Ui :=
    hpair.smooth.continuousOn.isOpen_inter_preimage hAo (isOpen_liftDomain P)
  have hUo : IsOpen Uo := hF.isOpen.inter <|
    (((B.radial i).continuous.comp continuous_fst).abs.continuousOn.sub
      (continuousOn_const.mul hw.smooth.continuousOn)).isOpen_inter_preimage
        hA isOpen_Ioi
  refine ⟨Uo ∪ Ui, hUo.union hUi, fun q hq ↦ ?_, IsControlled.of_locally
    (fun ψ hψ ↦ (hG ψ hψ).1.continuous) ?_⟩
  · have hD := h.dom j q hq
    by_cases hr : 3 / 4 * w q < |B.radial i q.1|
    · exact Or.inl ⟨hF.subset hq, hD, sub_pos.2 hr⟩
    · have hr' : |B.radial i q.1| < ε q := by linarith [hw.pos _ hD, hwε _ hD]
      have hq' : π q ∈ S i.succ := h.proj_mem i j hji q hq hr'
      refine Or.inr ⟨⟨⟨⟨hF.subset hq, (hN j).1.subset hq⟩, hD⟩, hC.subset hq',
        (hN i.succ).1.subset hq'⟩, ?_⟩
      exact (IsLift.mk B.isScalarProduct (B.proj_proj le_rfl) (B.proj_symm _)
        (h.submersive i j hji q hq hr') ((hN j).2 q hq)
        ((hN i.succ).2 _ hq')).isInvertible_liftMid
  rintro q (hq | hq)
  · refine ⟨Uo, hUo, hq, ((hF.controlled.mono inter_subset_left).congr hUo fun x hx ↦ ?_).mono
      inter_subset_right⟩
    have hr : 0 < |B.radial i x.1| - 3 / 4 * w x := hx.2.2
    rw [corrected, B.cutoff_eq_zero (hw.pos _ hx.2.1) (by linarith), zero_smul, add_zero]
  · refine ⟨Ui, hUi, hq, IsControlled.mono ?_ inter_subset_right⟩
    have hsub : Ui ⊆ A := inter_subset_left
    have hFc : IsControlled Γ F Ui := hF.controlled.mono fun x hx ↦ hx.1.1.1.1
    have hconst : ∀ L : E →L[ℝ] E, IsControlled Γ (fun _ : E × V ↦ L) Ui :=
      fun L ↦ IsControlled.of_contDiff contDiff_const
    exact hFc.add (((B.isControlled_cutoff i hw hwψ).mono
      fun x hx ↦ hx.1.1.2).smul
      (((hpair.mono hsub).comp_contDiffOn hUi (isOpen_liftDomain P) (contDiffOn_lift P)
        fun x hx ↦ hx.2).clm_comp
        ((((hC.controlled.comp (hidc.mono hsub) hUi hC.isOpen fun x hx ↦ hx.1.2.1).clm_comp
          (hconst P) hUi).sub ((hconst P).clm_comp hFc hUi) hUi)) hUi) hUi) hUi

variable {B}

/-- **A correction.** A field over the deeper fields in the bands up to `i` is corrected to one
over them in those bands and that of `i`, of half the width. -/
theorem IsLevel.exists_succ (h : B.IsBandedStrata d S D ε) (hε' : B.IsWidthOn D ε)
    (hG : IsSmoothAlong d S D ε Γ)
    (hN : ∀ j, IsProjectionField Γ (S j) (N j) (W₀ j) ∧
      ∀ q ∈ S j, IsNormalProj B.form (tangent (S j) q) (N j q))
    (hw : B.IsWidthOn D w) (hwψ : IsControlled Γ w D) (hwε : ∀ q ∈ D, w q ≤ ε q)
    (hdeep : ∀ i, j < i → B.IsLevel Γ S w C i k (C i) (WC i))
    (hF : B.IsLevel Γ S w C j n F W) :
    ∃ F' W', B.IsLevel Γ S (fun x ↦ w x / 2) C j (n + 1) F' W' := by
  have hhalf : ∀ q ∈ S j, w q / 2 ≤ w q := fun q hq ↦ by
    linarith [hw.pos _ (h.dom j q hq)]
  by_cases hband : ∃ i : Fin k, (i : ℕ) = n ∧ j ≤ i.castSucc
  swap
  · refine ⟨F, W, { hF.mono (w' := fun x ↦ w x / 2) hhalf with proj := fun i hi hji ↦ ?_ }⟩
    refine (hF.mono (w' := fun x ↦ w x / 2) hhalf).proj i ?_ hji
    exact (Nat.lt_succ_iff.1 hi).lt_of_ne fun h' ↦ hband ⟨i, h', hji⟩
  obtain ⟨i, rfl, hji⟩ := hband
  have hlt : j < i.succ := lt_of_le_of_lt hji i.castSucc_lt_succ
  have hC := hdeep _ hlt
  obtain ⟨U, hU, hSU, hUc⟩ :=
    B.exists_isControlled_corrected h hG hN hji hw hwψ hwε hC.field hF.field
  set P := B.proj i.succ
  set π : E × V → E × V := B.projPoint i
  have hp : ∀ q ∈ S j, 0 < w q := fun q hq ↦ hw.pos _ (h.dom j q hq)
  -- the width at the images in the deeper strata, at the reflections and at the moved points
  have hwπ : ∀ (i' : Fin k), ∀ q ∈ S j, w (B.projPoint i' q) = w q ∧ ε (B.projPoint i' q) = ε q :=
    fun i' q hq ↦ ⟨(hw.proj _ q (h.dom j q hq)).2, (hε'.proj _ q (h.dom j q hq)).2⟩
  have hwf : ∀ (i' : Fin k), ∀ q ∈ S j, w (B.flip i' q.1, q.2) = w q := fun i' q hq ↦
    (hw.flip i' (h.dom j q hq)).2
  have hws : ∀ (i' : Fin k) (a : ℝ), ∀ q ∈ S j, w (B.slide i' a q.1, q.2) = w q :=
    fun i' a q hq ↦ (hw.slide i' a q (h.dom j q hq)).2
  have hε : ∀ q ∈ S j, ∀ {x : ℝ}, |x| < w q → |x| < ε q :=
    fun q hq _ hx ↦ hx.trans_le (hwε _ (h.dom j q hq))
  have hkerF : ∀ q ∈ S j, ∀ v, F q v = 0 ↔ v ∈ tangent (S j) q := fun q hq v ↦ by
    rw [tangent, ← hF.field.ker_eq q hq]
    rfl
  have hidF : ∀ q ∈ S j, ∀ v, F q (F q v) = F q v := fun q hq v ↦
    DFunLike.congr_fun (hF.field.idem q hq).eq v
  -- the lift and what is lifted, in the band
  have hlift : ∀ q ∈ S j, |B.radial i q.1| < w q → π q ∈ S i.succ ∧
      IsLift B.form P (tangent (S j) q) (tangent (S i.succ) (π q)) (N j q)
        (N i.succ (π q)) := fun q hq hr ↦ by
    have hq' : π q ∈ S i.succ := h.proj_mem i j hji q hq (hε q hq hr)
    exact ⟨hq', B.isScalarProduct, B.proj_proj le_rfl, B.proj_symm _,
      h.submersive i j hji q hq (hε q hq hr), (hN j).2 q hq, (hN i.succ).2 _ hq'⟩
  set δ : E × V → E → E := fun q v ↦ C i.succ (π q) (P v) - P (F q v)
  have hΔ : ∀ q v, B.correction N i C j F q v = lift P (N j q) (N i.succ (π q)) (δ q v) :=
    fun q v ↦ rfl
  have hδT : ∀ q ∈ S j, |B.radial i q.1| < w q → ∀ t ∈ tangent (S j) q, δ q t = 0 := by
    intro q hq hr t ht
    obtain ⟨hq', hl⟩ := hlift q hq hr
    have : P t ∈ tangent (S i.succ) (π q) := hl.apply_mem ht
    rw [tangent, ← hC.field.ker_eq _ hq'] at this
    show C i.succ (π q) (P t) - P (F q t) = 0
    rw [(hkerF q hq t).2 ht, map_zero, sub_zero]
    exact this
  have hPΔ : ∀ q ∈ S j, |B.radial i q.1| < w q → ∀ v,
      P (B.correction N i C j F q v) = δ q v := by
    intro q hq hr v
    obtain ⟨hq', hl⟩ := hlift q hq hr
    rw [hΔ, hl.apply_lift, hl.normalProj'.apply_mem hl.form ?_, sub_zero]
    have h1 : P (v - F q v) ∈ tangent (S i.succ) (π q) :=
      hl.apply_mem ((hkerF q hq _).1 (by rw [map_sub, hidF q hq, sub_self]))
    have h2 : P v - C i.succ (π q) (P v) ∈ tangent (S i.succ) (π q) := by
      rw [tangent, ← hC.field.ker_eq _ hq']
      show C i.succ (π q) _ = 0
      rw [map_sub, show C i.succ (π q) (C i.succ (π q) (P v)) = C i.succ (π q) (P v) from
        DFunLike.congr_fun (hC.field.idem _ hq').eq _, sub_self]
    have := (tangent (S i.succ) (π q)).sub_mem h1 h2
    rwa [map_sub, show P v - P (F q v) - (P v - C i.succ (π q) (P v)) = δ q v by
      show _ = C i.succ (π q) (P v) - P (F q v); abel] at this
  set G := B.corrected N i C w j F
  have hG0 : ∀ q v, G q v = F q v + B.cutoff i w q • B.correction N i C j F q v :=
    fun q v ↦ rfl
  -- the term added has values in the tangent space and kills it
  have hterm : ∀ q ∈ S j,
      (∀ v, B.cutoff i w q • B.correction N i C j F q v ∈ tangent (S j) q) ∧
      ∀ t ∈ tangent (S j) q, B.cutoff i w q • B.correction N i C j F q t = 0 := by
    intro q hq
    rcases B.cutoff_eq_zero_or i (hp q hq) with h0 | hr
    · simp [h0]
    obtain ⟨-, hl⟩ := hlift q hq hr
    exact ⟨fun v ↦ Submodule.smul_mem _ _ (hΔ q v ▸ hl.lift_mem _),
      fun t ht ↦ by rw [hΔ, hδT q hq hr t ht, map_zero, smul_zero]⟩
  have hproj : ∀ q ∈ S j, IsIdempotentElem (G q) ∧
      LinearMap.ker (G q).toLinearMap = tangent (S j) q := fun q hq ↦
    isIdempotentElem_add (Δ := B.cutoff i w q • B.correction N i C j F q) (hF.field.idem q hq)
      (hF.field.ker_eq q hq) (hterm q hq).1 (hterm q hq).2
  refine ⟨G, U, ⟨hU, hSU, hUc, fun q hq ↦ (hproj q hq).1, fun q hq ↦ (hproj q hq).2⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq v
    obtain ⟨h1, h2⟩ := hF.support q hq v
    refine ⟨?_, ?_⟩
    · rw [hG0, h1, show B.correction N i C j F q (v - B.proj j v) = 0 from ?_, smul_zero,
        add_zero]
      have hPx : P (v - B.proj j v) = 0 := by
        rw [map_sub, B.proj_proj hlt.le, sub_self]
      rw [hΔ, show δ q (v - B.proj j v) = 0 by
        show C i.succ (π q) (P (v - B.proj j v)) - P (F q _) = 0
        rw [h1, hPx, map_zero, sub_zero], map_zero]
    · rw [hG0, map_add, h2, h.proj_tangent ((hterm q hq).1 _)]
  · intro i' hji' q hq v
    have hcut : B.cutoff i w (B.flip i' q.1, q.2) = B.cutoff i w q := by
      simp only [cutoff, B.radial_flip_sq, hwf i' q hq]
    rw [hG0, hG0, hF.flip i' hji' q hq, hcut, map_add, map_smul]
    rcases B.cutoff_eq_zero_or i (hp q hq) with h0 | hr
    · rw [h0, zero_smul, zero_smul]
    have hq₂ : (B.flip i' q.1, q.2) ∈ S j := h.flip_mem i' j hji' q hq
    have hr₂ : |B.radial i (B.flip i' q.1)| < w (B.flip i' q.1, q.2) := by
      rw [hwf i' q hq]
      rwa [← sq_lt_sq₀ (abs_nonneg _) (hp q hq).le, sq_abs, B.radial_flip_sq, ← sq_abs,
        sq_lt_sq₀ (abs_nonneg _) (hp q hq).le]
    obtain ⟨hq', hl⟩ := hlift q hq hr
    obtain ⟨-, hl₂⟩ := hlift _ hq₂ hr₂
    have hπf : π (B.flip i' q.1, q.2) = (B.flip i' (π q).1, q.2) :=
      Prod.ext (B.proj_flip _ _ _) rfl
    have hδ : δ (B.flip i' q.1, q.2) (B.flip i' v) = B.flip i' (δ q v) := by
      show C i.succ (π (B.flip i' q.1, q.2)) (P (B.flip i' v)) - P (F _ (B.flip i' v)) =
        B.flip i' (C i.succ (π q) (P v) - P (F q v))
      rw [hπf, B.proj_flip, hC.flip_all (h.support _) i' hq', hF.flip i' hji' q hq, B.proj_flip,
        map_sub]
    rw [hΔ, hΔ, hδ, IsLift.lift_commute hl hl₂ (B.proj_flip _ _) ?_ ?_]
    · exact h.normalProj_flip hl.normalProj hl₂.normalProj
    · intro x
      have h₂' := hl₂.normalProj'
      rw [hπf] at h₂' ⊢
      exact h.normalProj_flip hl.normalProj' h₂' x
  · intro i' hji' q hq hr' v
    have hrw : |B.radial i' q.1| < w q := hr'.trans_le (hhalf q hq)
    rw [hG0, map_add, hF.radial_eq_zero i' hji' q hq hrw, zero_add, map_smul]
    rcases B.cutoff_eq_zero_or i (hp q hq) with h0 | hr
    · rw [h0, zero_smul]
    refine smul_eq_zero.2 (Or.inr ?_)
    obtain ⟨hq', hl⟩ := hlift q hq hr
    by_cases hle : i.succ ≤ i'.castSucc
    · have hrp : |B.radial i' (π q).1| < w (π q) := by
        rwa [(hwπ i q hq).1, B.radial_proj, if_pos hle]
      have h1 := hC.radial_eq_zero i' hle _ hq' hrp (P v)
      have h2 : ∀ x, B.radial i' (P x) = B.radial i' x := fun x ↦ by
        rw [B.radial_proj, if_pos hle]
      rw [← h2, hPΔ q hq hr]
      show B.radial i' (C i.succ (π q) (P v) - P (F q v)) = 0
      rw [map_sub, h1, h2, hF.radial_eq_zero i' hji' q hq hrw, sub_zero]
    · rw [hΔ]
      exact hl.lift_normal (h.dir_mem_tangent hji' hq (hε q hq hrw))
        (by rw [B.proj_dir, if_neg hle]) _
  · intro i' hji' q hq hr' a ha
    have hrw : |B.radial i' q.1| < w q := hr'.trans_le (hhalf q hq)
    have haw : |a| < w q := ha.trans_le (hhalf q hq)
    set q₂ : E × V := (B.slide i' a q.1, q.2)
    have hq₂ : q₂ ∈ S j := h.slide_mem i' j hji' q hq (hε q hq hrw) a (hε q hq haw)
    have hcut : B.cutoff i w q₂ = B.cutoff i w q := by
      by_cases hii : i = i'
      · subst hii
        rw [B.cutoff_eq_one (hp q hq) hr', B.cutoff_eq_one (q := q₂) (hp q₂ hq₂)]
        rwa [hws i a q hq, B.radial_slide, if_pos rfl]
      · simp only [cutoff, q₂, hws i' a q hq, B.radial_slide, if_neg hii]
    show F q₂ + B.cutoff i w q₂ • _ = F q + _
    rw [hcut, hF.slide i' hji' q hq hrw a haw]
    rcases B.cutoff_eq_zero_or i (hp q hq) with h0 | hr
    · rw [h0, zero_smul, zero_smul]
    congr 2
    obtain ⟨hq', hl⟩ := hlift q hq hr
    have hN₂ : N j q₂ = N j q := by
      refine ((hN j).2 q hq).eq ?_ B.isScalarProduct
      have := (hN j).2 q₂ hq₂
      rwa [h.tangent_slide hε' hji' hq (hε q hq hrw) (hε q hq haw)] at this
    have hπ₂ : N i.succ (π q₂) = N i.succ (π q) ∧ C i.succ (π q₂) = C i.succ (π q) := by
      by_cases hle : i.succ ≤ i'.castSucc
      · have hrp : |B.radial i' (π q).1| < w (π q) := by
          rwa [(hwπ i q hq).1, B.radial_proj, if_pos hle]
        have hap : |a| < w (π q) := by rwa [(hwπ i q hq).1]
        have hrε : |B.radial i' (π q).1| < ε (π q) := by
          rw [(hwπ i q hq).1] at hrp
          rw [(hwπ i q hq).2]
          exact hε q hq hrp
        have haε : |a| < ε (π q) := by
          rw [(hwπ i q hq).2]
          exact hε q hq haw
        rw [show π q₂ = (B.slide i' a (π q).1, q.2) from
          Prod.ext (by rw [show (π q₂).1 = P (B.slide i' a q.1) from rfl, B.proj_slide,
            if_pos hle]) rfl]
        refine ⟨((hN i.succ).2 _ hq').eq ?_ B.isScalarProduct, hC.slide i' hle _ hq' hrp a hap⟩
        have := (hN i.succ).2 _
          (h.slide_mem i' i.succ hle _ hq' hrε a haε)
        rwa [h.tangent_slide hε' hle hq' hrε haε] at this
      · rw [show π q₂ = π q from
          Prod.ext (by rw [show (π q₂).1 = P (B.slide i' a q.1) from rfl, B.proj_slide,
            if_neg hle]) rfl]
        exact ⟨rfl, rfl⟩
    show (lift P (N j q₂) (N i.succ (π q₂))).comp _ = (lift P (N j q) (N i.succ (π q))).comp _
    rw [hN₂, hπ₂.1, hπ₂.2, hF.slide i' hji' q hq hrw a haw]
  · intro i' hi' hji' q hq hr' v
    have hrw : |B.radial i' q.1| < w q := hr'.trans_le (hhalf q hq)
    rcases (Nat.lt_succ_iff.1 hi').eq_or_lt with heq | hlt'
    · obtain rfl : i' = i := Fin.ext heq
      rw [hG0, B.cutoff_eq_one (hp q hq) hr', one_smul, map_add, hPΔ q hq hrw]
      show P (F q v) + (C i'.succ (π q) (P v) - P (F q v)) = _
      abel
    have hle : i'.succ ≤ i.castSucc := Fin.le_def.2 (by simp; omega)
    have hlt₂ : j < i'.succ := lt_of_le_of_lt hji' i'.castSucc_lt_succ
    have hproj := hF.proj i' hlt' hji' q hq hrw
    rw [hG0, map_add, hproj, map_smul]
    rcases B.cutoff_eq_zero_or i (hp q hq) with h0 | hr
    · rw [h0, zero_smul, add_zero]
    suffices hδ0 : δ q v = 0 by rw [hΔ, hδ0, map_zero, map_zero, smul_zero, add_zero]
    have hPP : ∀ x, P (B.proj i'.succ x) = P x :=
      B.proj_proj (hle.trans i.castSucc_lt_succ.le)
    have hri : |B.radial i (B.proj i'.succ q.1)| < w (B.projPoint i' q) := by
      rwa [(hwπ i' q hq).1, B.radial_proj, if_pos hle]
    show C i.succ (π q) (P v) - P (F q v) = 0
    rw [← hPP (F q v), hproj, (hdeep _ hlt₂).proj i i.isLt hle _
      (h.proj_mem i' j hji' q hq (hε q hq hrw)) hri, hPP, hPP, sub_self]

variable [FiniteDimensional ℝ V]

/-- **Banded fields.** A banded family smooth along `Γ` has a banded field, in bands a fixed
multiple as wide. -/
theorem exists_bandedField (h : B.IsBandedStrata d S D ε) (hε : B.IsWidthOn D ε)
    (hG : IsSmoothAlong d S D ε Γ) :
    ∃ (c : ℝ) (W : Fin (k + 1) → Set (E × V)) (C : Fin (k + 1) → E × V → E →L[ℝ] E),
      0 < c ∧ c ≤ 1 ∧ B.IsBandedField Γ S (fun x ↦ c * ε x) C W := by
  obtain ⟨N, W₀, hN⟩ := h.exists_normalProjField hG
  have hwc : ∀ c : ℝ, IsControlled Γ (fun x ↦ c * ε x) D := fun c ↦
    (IsControlled.mk hε.smooth fun ψ hψ ↦ (hG ψ hψ).2.1).comp_contDiff hε.isOpen
      (contDiff_const.mul contDiff_id)
  have hbase : ∀ j C, B.IsLevel Γ S ε C j 0 (N j) (W₀ j) := fun j C ↦ by
    have hA := (hN j).2
    refine ⟨(hN j).1, fun q hq v ↦ ⟨?_, ?_⟩, fun i hji q hq ↦ ?_, fun i hji q hq hr v ↦ ?_,
      fun i hji q hq hr a ha ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · refine (hA q hq).apply_of_normal B.isScalarProduct fun t ht ↦ ?_
      rw [← h.proj_tangent ht, B.proj_symm, map_sub (B.proj j), B.proj_proj le_rfl, sub_self,
        map_zero]
    · have := h.proj_tangent ((hA q hq).sub_mem (B.proj j v))
      rwa [map_sub, B.proj_proj le_rfl, sub_right_inj] at this
    · exact h.normalProj_flip (hA q hq) (hA _ (h.flip_mem i j hji q hq))
    · exact (hA q hq).normal _ (h.dir_mem_tangent hji hq hr) v
    · refine (hA q hq).eq ?_ B.isScalarProduct
      have := hA _ (h.slide_mem i j hji q hq hr a ha)
      rwa [h.tangent_slide hε hji hq hr ha] at this
  -- the fields of the last `m` strata
  suffices hgood : ∀ m, ∃ (c : ℝ) (W : Fin (k + 1) → Set (E × V))
      (C : Fin (k + 1) → E × V → E →L[ℝ] E), 0 < c ∧ c ≤ 1 ∧
        ∀ j : Fin (k + 1), k < (j : ℕ) + m → B.IsLevel Γ S (fun x ↦ c * ε x) C j k (C j) (W j) by
    obtain ⟨c, W, C, hc, hc1, hL⟩ := hgood (k + 1)
    exact ⟨c, W, C, hc, hc1, fun j ↦ (hL j (by omega)).field,
      fun j ↦ (hL j (by omega)).support, fun i j ↦ (hL j (by omega)).flip i,
      fun i j ↦ (hL j (by omega)).radial_eq_zero i, fun i j ↦ (hL j (by omega)).slide i,
      fun i j ↦ (hL j (by omega)).proj i i.isLt⟩
  intro m
  induction m with
  | zero => exact ⟨1, W₀, N, one_pos, le_rfl, fun j hj ↦ absurd j.isLt (by omega)⟩
  | succ m ih =>
    obtain ⟨c, W, C, hc, hc1, hL⟩ := ih
    by_cases hm : m ≤ k
    swap
    · exact ⟨c, W, C, hc, hc1, fun j _ ↦ hL j (by omega)⟩
    let j₀ : Fin (k + 1) := ⟨k - m, by omega⟩
    -- the corrections band after band
    have hbands : ∀ n, ∃ (c' : ℝ) (F : E × V → E →L[ℝ] E) (U : Set (E × V)),
        0 < c' ∧ c' ≤ c ∧ B.IsLevel Γ S (fun x ↦ c' * ε x) C j₀ n F U := by
      intro n
      induction n with
      | zero =>
        refine ⟨c, N j₀, W₀ j₀, hc, le_rfl, (hbase j₀ C).mono fun q hq ↦ ?_⟩
        exact mul_le_of_le_one_left (hε.pos _ (h.dom _ q hq)).le hc1
      | succ n ihn =>
        obtain ⟨c', F, U, hc', hcc, hF⟩ := ihn
        obtain ⟨F', U', hF'⟩ := IsLevel.exists_succ (WC := W) (w := fun x ↦ c' * ε x) h hε hG hN
          (hε.const_mul hc') (hwc c')
          (fun x hx ↦ mul_le_of_le_one_left (hε.pos x hx).le (hcc.trans hc1))
          (fun i hi ↦ (hL i (by have := Fin.lt_def.1 hi; simp [j₀] at this; omega)).mono
            fun q hq ↦ mul_le_mul_of_nonneg_right hcc (hε.pos _ (h.dom i q hq)).le) hF
        exact ⟨c' / 2, F', U', by positivity, by linarith, hF'.mono fun q _ ↦
          le_of_eq (by ring)⟩
    obtain ⟨c', F, U, hc', hcc, hF⟩ := hbands k
    have hne : ∀ i, j₀ < i → Function.update C j₀ F i = C i :=
      fun i hi ↦ Function.update_of_ne hi.ne' F C
    refine ⟨c', Function.update W j₀ U, Function.update C j₀ F, hc', hcc.trans hc1,
      fun j hj ↦ ?_⟩
    by_cases hjj : j = j₀
    · subst hjj
      rw [Function.update_self, Function.update_self]
      exact hF.congr_deeper hne
    · have hlt : j₀ < j := by
        refine Fin.lt_def.2 ?_
        have : (j : ℕ) ≠ k - m := fun h' ↦ hjj (Fin.ext h')
        simp [j₀]; omega
      rw [Function.update_of_ne hjj, Function.update_of_ne hjj]
      refine ((hL j ?_).congr_deeper fun i hi ↦ hne i (hlt.trans hi)).mono fun q hq ↦
        mul_le_mul_of_nonneg_right hcc (hε.pos _ (h.dom j q hq)).le
      have := Fin.lt_def.1 hlt
      simp [j₀] at this
      omega

end StrataCoords

end CobordismSingularities.StrataSmoothing
