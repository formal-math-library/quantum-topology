import Canon.CobordismGeneral.Values.Proofs.Overlap.ValueMaps
import Canon.CobordismProgram.Wall.Proofs.Labels.Local

/-!
# Labels on a wall of dimension one

On a wall of dimension one a label is a number, a framed critical point is one where this number
is nonzero unless the Hessian is positive and has the sign of the cubic term at a birth, and the
data are completed by taking the covector equal to it.  So the completed bordisms with a collar
and the top of the collared filtration differ by straight homotopies of labels, and forgetting the
labels on the top of the collared filtration is local.

## Main results

* `CobordismProgram.Wall.isCompletedData_ofJet_zero_iff`: completed data in dimension one.
* `CobordismProgram.Wall.isWeakEquivalence_toCollarTop_zero_app`.
* `CobordismProgram.Wall.isLocal_forgetCollar_two`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType CriticalData CriticalJet ofJet chartJet criticalData_eq_ofJet)
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel mapLabels labelCovector
  covectorEquiv IsAdapted IsFramedPivot IsPivot IsFlagVector IsCompleted flag mem_flag_of_le
  eq_zero_of_mem_flag_zero posIndex exists_posIndex formMatrix dotProduct_formMatrix
  rank_add_posIndex_le isAdaptedWith_ofJet_iff)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Collar (collarSub collarFiltration)
open scoped Matrix unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

/-- The vector of a line. -/
abbrev vec₁ : Fin 1 → ℝ := fun _ ↦ 1

/-- A vector of the line is a multiple of the standard one. -/
theorem eq_smul_one (v : Fin 1 → ℝ) : v = v 0 • vec₁ :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; simp

/-- The allowed data on a line: the label is nonzero unless the Hessian is positive and has the
sign of the cubic term at a birth. -/
theorem label_of_isInFiltration_two {z : CriticalJet 1}
    (h : CriticalData.IsInFiltration 2 (ofJet z)) :
    (z.1 vec₁ vec₁ ≤ 0 → z.2.2.2 0 0 ≠ 0) ∧
      (z.1 vec₁ vec₁ = 0 → 0 < z.2.1 vec₁ vec₁ vec₁ * z.2.2.2 0 0) := by
  rcases CriticalData.isInFiltration_succ _ |>.1 h with ⟨i, hi, hM⟩ | ⟨i, hi, hB⟩
  · obtain ⟨h', P, hP, hpos, hli⟩ := hM
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have hz : P vec₁ = 0 := by
        have hr := hP.finrank_range
        rw [Submodule.finrank_eq_zero] at hr
        exact (Submodule.mem_bot ℝ).1 (hr ▸ LinearMap.mem_range_self P vec₁)
      have h₁ : 0 < z.1 vec₁ vec₁ := hpos vec₁ hz fun h0 ↦ one_ne_zero (congrFun h0 0)
      exact ⟨fun h ↦ absurd h h₁.not_ge, fun h ↦ absurd h h₁.ne'⟩
    · have hne : P (z.2.2.2 0) ≠ 0 := hli.ne_zero (0 : Fin 1)
      have hw : z.2.2.2 0 0 ≠ 0 := fun h0 ↦ hne (by rw [eq_smul_one (z.2.2.2 0), h0]; simp)
      have hn : z.1 (P (z.2.2.2 0)) (P (z.2.2.2 0)) < 0 := hP.neg _ hne
      rw [eq_smul_one (P (z.2.2.2 0))] at hn
      simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hn
      refine ⟨fun _ ↦ hw, fun h0 ↦ ?_⟩
      rw [h0, mul_zero, mul_zero] at hn
      exact absurd hn (lt_irrefl _)
  · obtain ⟨h', P, v, u, hP, -, hv, hker, -, -, ⟨c, hc⟩, -, hu, hpos⟩ := hB
    obtain rfl : i = 0 := by omega
    have hz : P u = 0 := by
      have hr := hP.finrank_range
      rw [Submodule.finrank_eq_zero] at hr
      exact (Submodule.mem_bot ℝ).1 (hr ▸ LinearMap.mem_range_self P u)
    rw [hz, sub_zero] at hc
    subst hc
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by rw [eq_smul_one v, h0, zero_smul])
    have h0 : z.1 vec₁ vec₁ = 0 := by
      have hk : z.1 v vec₁ = 0 := hker vec₁
      rw [eq_smul_one v] at hk
      simpa [hv0] using hk
    have hu' : z.2.2.2 0 0 * (c * v 0) = 1 := by simpa [ofJet, dotProduct] using hu
    have hp' : 0 < c * v 0 * v 0 * (v 0 * (v 0 * (v 0 * z.2.1 vec₁ vec₁ vec₁))) := by
      have : 0 < ((c • v) ⬝ᵥ v) * z.2.1 v v v := hpos
      rw [eq_smul_one v] at this
      simpa [dotProduct, mul_assoc] using this
    refine ⟨fun _ h ↦ by simp [h] at hu', fun _ ↦ ?_⟩
    have key : 0 < z.2.1 vec₁ vec₁ vec₁ * z.2.2.2 0 0 * ((c * v 0) ^ 2 * (v 0) ^ 4) := by
      have e : z.2.1 vec₁ vec₁ vec₁ * z.2.2.2 0 0 * ((c * v 0) ^ 2 * (v 0) ^ 4) =
          z.2.2.2 0 0 * (c * v 0) *
            (c * v 0 * v 0 * (v 0 * (v 0 * (v 0 * z.2.1 vec₁ vec₁ vec₁)))) := by
        ring
      rwa [e, hu', one_mul]
    exact pos_of_mul_pos_left key (by positivity)

/-- **Completed data on a line**: at a nonpositive Hessian the covector and the list agree in sign
and at a degenerate one the covector has the sign of the cubic term. -/
theorem isCompletedData_ofJet_zero_iff (z : CriticalJet 1 (PairLabel 0)) :
    IsCompletedData (ofJet z) ↔
      (z.1 vec₁ vec₁ ≤ 0 → 0 < z.2.2.2.1 0 * z.2.2.2.2 0 0) ∧
        (z.1 vec₁ vec₁ = 0 → 0 < z.2.1 vec₁ vec₁ vec₁ * z.2.2.2.1 0) := by
  obtain ⟨H, T, s, a, w⟩ := z
  have he : (vec₁ : Fin 1 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hH : ∀ v u : Fin 1 → ℝ, H v u = v 0 * (u 0 * H vec₁ vec₁) := fun v u ↦ by
    conv_lhs => rw [eq_smul_one v, eq_smul_one u]
    simp [mul_left_comm]
  have hT : ∀ v : Fin 1 → ℝ, T v v v = v 0 * (v 0 * (v 0 * T vec₁ vec₁ vec₁)) := fun v ↦ by
    conv_lhs => rw [eq_smul_one v]
    simp
  have hω : ∀ v : Fin 1 → ℝ, covectorEquiv 1 a v = a 0 * v 0 := fun v ↦ by
    simp [covectorEquiv, dotProduct]
  have hR : ∀ h : H vec₁ vec₁ ≤ 0, CobordismGeneral.IsNegativeProjection (formMatrix H) 1 1 :=
    fun h ↦
      { transpose_eq := Matrix.transpose_one
        mul_self := one_mul _
        commute := by simp
        trace_eq := by simp
        nonpos := fun v ↦ by
          rw [Matrix.one_mulVec, dotProduct_formMatrix, hH, ← mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
        nonneg := fun v ↦ by simp }
  constructor
  · rintro ⟨-, hJ⟩
    obtain ⟨hA, hW⟩ := (isAdaptedWith_ofJet_iff (H, T, s, a, w)).1 hJ
    simp only [CobordismGeneral.FramedFunctions.labelCovector_apply] at hA hW
    constructor
    · intro h
      have hflag : IsFlagVector H (0 : Fin 1).val (0 : Fin 1).val vec₁ := by
        refine ⟨⟨mem_flag_of_le le_rfl _, fun v hv ↦ by
          simp [eq_zero_of_mem_flag_zero hv]⟩, h, ?_, ?_⟩
        · obtain ⟨V, hV, hd, -⟩ := exists_posIndex (-H) (0 : Fin 1).val
          rw [← hd, Submodule.finrank_eq_zero.2
            ((Submodule.eq_bot_iff V).2 fun x hx ↦ eq_zero_of_mem_flag_zero (hV hx))]
          exact Nat.zero_le _
        · have := rank_add_posIndex_le (hR h)
          simp only [Fin.val_zero, zero_add]
          omega
      have hlt := hW 0 0 1 1 vec₁ he hflag 1 1 (hR h) (hR h) Nat.one_pos
      simpa [hω, dotProduct, Finset.sum_filter] using hlt
    · intro h
      have := hA.2 vec₁ he (ContinuousLinearMap.ext fun u ↦
        (hH vec₁ u).trans (by rw [h, mul_zero, mul_zero]; rfl))
      simpa [hω] using this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v u ↦ show H v u = H u v by rw [hH, hH u v]; ring,
      (isAdaptedWith_ofJet_iff (H, T, s, a, w)).2 ⟨⟨fun j hj u hu hp hle ↦ ?_, fun u hu hker ↦ ?_⟩,
        fun j q r r' u hu hflag R R' hR₁ hR₂ hqr ↦ ?_⟩⟩
    all_goals simp only [CobordismGeneral.FramedFunctions.labelCovector_apply, hω]
    · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by rw [eq_smul_one u, h0, zero_smul])
      have hle' : H vec₁ vec₁ ≤ 0 := by
        rw [hH, ← mul_assoc] at hle
        exact nonpos_of_mul_nonpos_right hle (mul_self_pos.2 hu0)
      exact mul_ne_zero (left_ne_zero_of_mul (h₁ hle').ne') hu0
    · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by rw [eq_smul_one u, h0, zero_smul])
      have h0 : H vec₁ vec₁ = 0 := by
        have := congrArg (· vec₁) hker
        simpa [hH u vec₁, hu0] using this
      rw [hT, show u 0 * (u 0 * (u 0 * T vec₁ vec₁ vec₁)) * (a 0 * u 0) =
        (u 0) ^ 4 * (T vec₁ vec₁ vec₁ * a 0) by ring]
      exact mul_pos (by positivity) (h₂ h0)
    · have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by rw [eq_smul_one u, h0, zero_smul])
      obtain rfl := Fin.fin_one_eq_zero q
      have hr : (r : ℕ) = 1 := by
        have := r.2
        simp only [Fin.val_zero] at hqr
        omega
      have hle' : H vec₁ vec₁ ≤ 0 := by
        have := hflag.2.1
        rw [hH, ← mul_assoc] at this
        exact nonpos_of_mul_nonpos_right this (mul_self_pos.2 hu0)
      have hR1 : R = 1 := by
        have ht := hR₁.trace_eq
        simp only [hr, Nat.cast_one, Matrix.trace, Matrix.diag_apply] at ht
        ext i l
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero l, Matrix.one_apply_eq]
        exact (Fin.sum_univ_one _).symm.trans ht
      rw [Finset.sum_eq_zero fun p hp ↦ absurd (Fin.fin_one_eq_zero p) (Finset.mem_filter.1 hp).2.2,
        hR1, Matrix.one_mulVec]
      rw [show w 0 ⬝ᵥ u = w 0 0 * u 0 from Fin.sum_univ_one _]
      rw [show a 0 * u 0 * (w 0 0 * u 0) = u 0 * u 0 * (a 0 * w 0 0) by ring]
      exact mul_pos (mul_self_pos.2 hu0) (h₁ hle')

/-- The covector and the list of a label of the bordism on a wall of dimension one. -/
def pairOfLabel : (Fin 2 → Fin 2 → ℝ) →L[ℝ] PairLabel 0 :=
  let p : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) 0)
  (ContinuousLinearMap.pi fun _ ↦ p).prod
    (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦ p)

/-- It takes the number on the wall twice. -/
theorem pairOfLabel_apply (l : Fin 2 → Fin 2 → ℝ) :
    pairOfLabel l = ((fun _ ↦ l 0 0), fun _ _ ↦ l 0 0) :=
  rfl

/-- The number on the wall of a padded list. -/
theorem padLabel_zero_apply (l : PairLabel 0) : padLabel 0 l 0 0 = l.2 0 0 :=
  congrFun (congrFun (wallLabel_padLabel l) 0) 0

section Blend

variable {N : ℕ} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] (P : L →L[ℝ] L)

/-- The labels moved in a straight line towards their images. -/
def blendValue : C(I × {_x : (labelType N L).Value // True}, (labelType N L).Value) :=
  ⟨fun q ↦ ((q.2.1.1, (1 - (q.1 : ℝ)) • q.2.1.2 + (q.1 : ℝ) • P q.2.1.2) :
      (Fin N → Ambient N) × L), by
    have h : Continuous fun q : I × {_x : (labelType N L).Value // True} ↦
        (q.2.1 : (Fin N → Ambient N) × L) := continuous_subtype_val.comp continuous_snd
    have hr : Continuous fun q : I × {_x : (labelType N L).Value // True} ↦ (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact h.fst.prodMk (((continuous_const.sub hr).smul h.snd).add
      (hr.smul (P.continuous.comp h.snd)))⟩

/-- The moved labels keep the frames. -/
theorem isValueMap_blendValue (t : I) : CobordismGeneral.Values.IsValueMap
    ((blendValue (N := N) P).comp
      ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩) :=
  fun _ _ _ _ h ↦ h

/-- A family with moved labels. -/
def blendLabels {m : ℕ} {k : Fin N → ℕ} {a : SimplexCategory}
    (u : C(Canon.TopologicalSimplex a.len, I))
    (x : StructuredFamily (fieldStructure (labelType N L)) m k a) :
    StructuredFamily (fieldStructure (labelType N L)) m k a :=
  CobordismGeneral.Values.moveValue (blendValue P) (isValueMap_blendValue P) u x fun _ ↦ trivial

/-- Moved by zero the labels stay. -/
theorem blendLabels_of_zero {m : ℕ} {k : Fin N → ℕ} {a : SimplexCategory}
    (x : StructuredFamily (fieldStructure (labelType N L)) m k a)
    (u : C(Canon.TopologicalSimplex a.len, I)) (hu : ∀ s, (u s : ℝ) = 0) :
    blendLabels P u x = x :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl <| by
    change (1 - (u p.2 : ℝ)) • _ + (u p.2 : ℝ) • _ = _
    rw [hu, sub_zero, one_smul, zero_smul, add_zero]
    rfl

variable {A : Local.Sub (fieldBord (labelType N L))}
  (hA : ∀ {d : Local.Index N} {K : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType N L)).obj d).obj K}
    (u : C(Canon.TopologicalSimplex K.unop.len, I)),
    A.Mem z → A.Mem (blendLabels P u (z : StructuredFamily (fieldStructure (labelType N L)) _ _ _)))

include hA in
/-- The homotopy of moving the labels inside a class. -/
def blendHomotopy (d : Local.Index N) : A.toDiagram.obj d ⊗ Δ[1] ⟶ A.toDiagram.obj d where
  app _ := ↾fun z ↦ ⟨blendLabels P (edgeParam z.2) z.1.1, hA _ z.1.2⟩
  naturality K K' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ hp ↦ Prod.ext rfl ?_)
    change (1 - (edgeParam ((Δ[1] : SSet.{0}).map g z.2) p.2 : ℝ)) • _ +
      (edgeParam ((Δ[1] : SSet.{0}).map g z.2) p.2 : ℝ) • _ = _
    rw [edgeParam_map]
    rfl

include hA in
/-- A self-map which applies the linear map to the labels is homotopic to the identity. -/
theorem homotopyClass_mk_eq_id_of_labels {d : Local.Index N}
    {f : A.toDiagram.obj d ⟶ A.toDiagram.obj d}
    (hf : ∀ {K : SimplexCategoryᵒᵖ} (z : (A.toDiagram.obj d).obj K)
      (u : C(Canon.TopologicalSimplex K.unop.len, I)), (∀ s, (u s : ℝ) = 1) →
        (f.app K z).1 =
          blendLabels P u (z.1 : StructuredFamily (fieldStructure (labelType N L)) _ _ _)) :
    HomotopyClass.mk f = HomotopyClass.mk (𝟙 _) := by
  refine (HomotopyClass.mk_eq_of_homotopy
    { h := blendHomotopy P hA d, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
  · exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <|
      blendLabels_of_zero P z.1 _ fun s ↦ edgeParam_ι₀ z s
  · exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
      (hf z _ fun s ↦ edgeParam_ι₁ z s).symm
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Blend

/-- Relabelling the top of the collared filtration by the number on the wall gives completed
data. -/
theorem pairOfLabel_mem {d : Local.Index 2} {K : SimplexCategoryᵒᵖ}
    (z : ((collarFiltration 1 2).toDiagram.obj d).obj K) :
    (Local.Sub.inter (sideSub (completedSide 0)) (collarSub 1 (PairLabel 0))).Mem
      (((fieldBordMap (D := labelType 2) (E := labelType 2 (PairLabel 0))
        ⟨fun v ↦ (v.1, pairOfLabel v.2),
          continuous_fst.prodMk (pairOfLabel.continuous.comp continuous_snd)⟩
        fun _ _ h ↦ h).app d).app K z.1) := by
  have hz := (Folded.collarFiltration_eq (n := 0) 2).le _ z.2
  refine ⟨⟨fun p h0 ↦ ⟨(hz.1.1 p h0).1, fun c hc hcrit ↦ ?_⟩, hz.1.2⟩,
    ⟨hz.2.frame_tangent, hz.2.frame_normal, hz.2.product⟩⟩
  have h := label_of_isInFiltration_two (by
    rw [← criticalData_eq_ofJet hc.contDiffAt_snd]
    exact (hz.1.1 p h0).2 c hc hcrit)
  rw [criticalData_eq_ofJet hc.contDiffAt_snd, isCompletedData_ofJet_zero_iff]
  refine ⟨fun hle ↦ ?_, fun h0' ↦ h.2 h0'⟩
  exact mul_self_pos.2 (h.1 hle)

/-- The completed bordisms with a collar relabelled from the top of the collared filtration. -/
def ofCollarTopTwo : (collarFiltration 1 2).toDiagram ⟶
    (Local.Sub.inter (sideSub (completedSide 0)) (collarSub 1 (PairLabel 0))).toDiagram :=
  Local.Sub.lift ((collarFiltration 1 2).ι ≫ fieldBordMap (D := labelType 2)
    (E := labelType 2 (PairLabel 0))
    ⟨fun v ↦ (v.1, pairOfLabel v.2),
      continuous_fst.prodMk (pairOfLabel.continuous.comp continuous_snd)⟩
    fun _ _ h ↦ h) _ pairOfLabel_mem

/-- **In dimension two the completed bordisms with a collar are the top of the collared
filtration, up to homotopy.** -/
theorem isWeakEquivalence_toCollarTop_zero_app (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence ((toCollarTop 0).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ (ofCollarTopTwo.app d) ?_ ?_
  · refine homotopyClass_mk_eq_id_of_labels (pairOfLabel.comp (padLabel 0))
      (A := Local.Sub.inter (sideSub (completedSide 0)) (collarSub 1 (PairLabel 0)))
      (fun {d K z} u hz ↦ ⟨⟨fun p h0 ↦ ⟨(hz.1.1 p h0).1, fun c hc hcrit ↦ ?_⟩, hz.1.2⟩,
        ⟨hz.2.frame_tangent, hz.2.frame_normal, hz.2.product⟩⟩) fun z u hu ↦ ?_
    · have h := (hz.1.1 p h0).2 c hc hcrit
      rw [criticalData_eq_ofJet hc.contDiffAt_snd, isCompletedData_ofJet_zero_iff] at h ⊢
      set l : PairLabel 0 :=
        (value (z : StructuredFamily (fieldStructure (labelType 2 (PairLabel 0))) _ _ _) p).2
      set r : ℝ := (u p.1.2 : ℝ)
      have hr₀ : 0 ≤ r := (u p.1.2).2.1
      have hr₁ : 0 ≤ 1 - r := sub_nonneg.2 (u p.1.2).2.2
      have hw : (((1 - r) • l + r • pairOfLabel (padLabel 0 l) : PairLabel 0)).2 0 0 = l.2 0 0 := by
        simp [pairOfLabel_apply, padLabel_zero_apply]
        ring
      have ha : (((1 - r) • l + r • pairOfLabel (padLabel 0 l) : PairLabel 0)).1 0 =
          (1 - r) * l.1 0 + r * l.2 0 0 := by
        simp [pairOfLabel_apply, padLabel_zero_apply]
      refine ⟨fun hle ↦ ?_, fun h0' ↦ ?_⟩
      · change 0 < ((1 - r) • l + r • pairOfLabel (padLabel 0 l) : PairLabel 0).1 0 *
          ((1 - r) • l + r • pairOfLabel (padLabel 0 l) : PairLabel 0).2 0 0
        rw [hw, ha]
        have h₁ : 0 < l.1 0 * l.2 0 0 := h.1 hle
        have h₂ : 0 < l.2 0 0 * l.2 0 0 := mul_self_pos.2 (right_ne_zero_of_mul h₁.ne')
        rcases hr₀.eq_or_lt with hr | hr
        · rw [← hr]
          simpa using h₁
        · have := mul_pos hr h₂
          have := mul_nonneg hr₁ h₁.le
          nlinarith
      · change 0 < _ * ((1 - r) • l + r • pairOfLabel (padLabel 0 l) : PairLabel 0).1 0
        rw [ha]
        have h₁ : 0 < l.1 0 * l.2 0 0 := h.1 h0'.le
        set τ := (chartJet c l).2.1 vec₁ vec₁ vec₁
        have h₂ : 0 < τ * l.1 0 := h.2 h0'
        have h₃ : 0 < τ * l.2 0 0 := by
          have := mul_pos h₂ h₁
          have e : τ * l.1 0 * (l.1 0 * l.2 0 0) = τ * l.2 0 0 * (l.1 0 * l.1 0) := by ring
          rw [e] at this
          exact pos_of_mul_pos_left this (mul_self_nonneg _)
        change 0 < τ * ((1 - r) * l.1 0 + r * l.2 0 0)
        rcases hr₀.eq_or_lt with hr | hr
        · rw [← hr]
          simpa using h₂
        · have := mul_pos hr h₃
          have := mul_nonneg hr₁ h₂.le
          nlinarith
    · refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl ?_
      change pairOfLabel (padLabel 0 (value z.1 _).2) =
        (1 - (u p.2 : ℝ)) • (value z.1 _).2 + (u p.2 : ℝ) • pairOfLabel (padLabel 0 (value z.1 _).2)
      rw [hu, sub_self, zero_smul, one_smul]
      exact (zero_add _).symm
  · refine homotopyClass_mk_eq_id_of_labels ((padLabel 0).comp pairOfLabel)
      (fun {d K z} u hz ↦ ?_) fun z u hu ↦ ?_
    · have hz' := (Folded.collarFiltration_eq (n := 0) 2).le _ hz
      rw [Folded.collarFiltration_eq]
      refine ⟨⟨fun p h0 ↦ ⟨(hz'.1.1 p h0).1, fun c hc hcrit ↦ ?_⟩, hz'.1.2⟩,
        ⟨hz'.2.frame_tangent, hz'.2.frame_normal, hz'.2.product⟩⟩
      refine Eq.mpr (congrArg (fun a ↦ CriticalData.IsInFiltration 2
        (CobordismGeneral.criticalData c a)) ?_) ((hz'.1.1 p h0).2 c hc hcrit)
      funext i j
      obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      change (((1 - (u p.1.2 : ℝ)) • _ + (u p.1.2 : ℝ) • padLabel 0 (pairOfLabel _) :
        Fin 2 → Fin 2 → ℝ)) 0 0 = _
      simp [padLabel_zero_apply, pairOfLabel_apply, Folded.wallLabel]
      ring
    · refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl ?_
      change padLabel 0 (pairOfLabel (value z.1 _).2) =
        (1 - (u p.2 : ℝ)) • (value z.1 _).2 + (u p.2 : ℝ) • padLabel 0 (pairOfLabel (value z.1 _).2)
      rw [hu, sub_self, zero_smul, one_smul]
      exact (zero_add _).symm

/-- **Forgetting the labels on the top of the collared filtration is local in dimension two.** -/
theorem isLocal_forgetCollar_two : Local.IsLocal (forgetCollar 0 2) :=
  (Local.isLocal_of_levelwise isWeakEquivalence_toCollarTop_zero_app).of_comp_left
    isLocal_toCollarTop_forgetCollar

end CobordismProgram.Wall
