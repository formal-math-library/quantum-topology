import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model

/-!
# Models with linear lower times and a last time of profile plus form

Linear rows `L` give the lower times of a point of `ℝ^(d+1)`, and its last time is a profile `μ` of
these times plus the value of a bilinear form `B`, all moving with a parameter.  When the form
vanishes at no nonzero vector of the kernel of the rows, the points over the box of a grid form a
placed patch as soon as the last times from a direction on are submersive over the intervals of
that direction.  The quadratic models of Morse points and the models of births are of this kind,
with the rows without a role zero.

## Main definitions

* `CobordismGeneral.Generation.profileTimes`, `profileDeriv`: the times and their differential.
* `CobordismGeneral.Generation.profilePatches`, `IsProfileModel`: the patch and the conditions.

## Main results

* `CobordismGeneral.Generation.exists_profileDeriv_eq`, `exists_profileDeriv_eq_last`: criteria
  for submersiveness.
* `CobordismGeneral.Generation.IsProfileModel.isPlaced`.
* `CobordismGeneral.Generation.IsProfileModel.reindex`: faces of a model are models.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {d m : ℕ} {P : Type} [TopologicalSpace P]

/-- Continuous families of linear rows giving `d` lower times on `ℝ^(d+1)`. -/
abbrev Rows (P : Type) [TopologicalSpace P] (d : ℕ) : Type :=
  C(P, (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ))

/-- Continuous families of bilinear forms on `ℝ^(d+1)`. -/
abbrev Forms (P : Type) [TopologicalSpace P] (d : ℕ) : Type :=
  C(P, (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) →L[ℝ] ℝ)

variable (L : Rows P d) (μ : (Fin d → ℝ) × P → ℝ) (B : Forms P d)

/-- The last time: the profile of the lower times plus the form. -/
def profileLast (q : (Fin (d + 1) → ℝ) × P) : ℝ := μ (L q.2 q.1, q.2) + B q.2 q.1 q.1

/-- The times of the model: the rows, then the last time. -/
def profileTimes (q : (Fin (d + 1) → ℝ) × P) : Fin (d + 1) → ℝ :=
  Fin.snoc (L q.2 q.1) (profileLast L μ B q)

/-- The differential of the last time. -/
def profileLastDeriv (q : (Fin (d + 1) → ℝ) × P) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  (fibreDeriv μ (L q.2 q.1, q.2)).comp (L q.2) + (B q.2 q.1 + (B q.2).flip q.1)

/-- The differential of the times. -/
def profileDeriv (q : (Fin (d + 1) → ℝ) × P) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc (α := fun _ ↦ (Fin (d + 1) → ℝ) →L[ℝ] ℝ)
    (fun i ↦ (ContinuousLinearMap.proj i).comp (L q.2)) (profileLastDeriv L μ B q))

/-- A lower time is its row. -/
@[simp]
theorem profileTimes_castSucc (q : (Fin (d + 1) → ℝ) × P) (i : Fin d) :
    profileTimes L μ B q i.castSucc = L q.2 q.1 i :=
  Fin.snoc_castSucc ..

/-- The last time of the model. -/
@[simp]
theorem profileTimes_last (q : (Fin (d + 1) → ℝ) × P) :
    profileTimes L μ B q (Fin.last d) = μ (L q.2 q.1, q.2) + B q.2 q.1 q.1 :=
  Fin.snoc_last ..

/-- The differential of a lower time is its row. -/
@[simp]
theorem profileDeriv_castSucc (q : (Fin (d + 1) → ℝ) × P) (v : Fin (d + 1) → ℝ) (i : Fin d) :
    profileDeriv L μ B q v i.castSucc = L q.2 v i := by
  simp [profileDeriv]

/-- The differential of the last time of the model. -/
@[simp]
theorem profileDeriv_last (q : (Fin (d + 1) → ℝ) × P) (v : Fin (d + 1) → ℝ) :
    profileDeriv L μ B q v (Fin.last d) =
      fibreDeriv μ (L q.2 q.1, q.2) (L q.2 v) + (B q.2 q.1 v + B q.2 v q.1) := by
  simp [profileDeriv, profileLastDeriv]

variable {L μ B}

/-- **Submersiveness from a direction on.** The times from a direction on are submersive at a
point as soon as the rows from that direction on are onto and some vector which they annihilate
moves the last time. -/
theorem exists_profileDeriv_eq {q : (Fin (d + 1) → ℝ) × P} {r : Fin (d + 1)}
    (hrows : ∀ w : Fin d → ℝ, ∃ v, ∀ i : Fin d, r ≤ i.castSucc → L q.2 v i = w i)
    {u : Fin (d + 1) → ℝ} (hu : ∀ i : Fin d, r ≤ i.castSucc → L q.2 u i = 0)
    (hu' : profileDeriv L μ B q u (Fin.last d) ≠ 0) (w : Fin (d + 1) → ℝ) :
    ∃ v, ∀ r', r ≤ r' → profileDeriv L μ B q v r' = w r' := by
  obtain ⟨v₀, hv₀⟩ := hrows fun i ↦ w i.castSucc
  set a := profileDeriv L μ B q u (Fin.last d) with ha
  refine ⟨v₀ + ((w (Fin.last d) - profileDeriv L μ B q v₀ (Fin.last d)) / a) • u,
    fun r' hr ↦ ?_⟩
  cases r' using Fin.lastCases with
  | last =>
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, ← ha, smul_eq_mul,
      div_mul_cancel₀ _ hu', add_sub_cancel]
  | cast i => simp [hv₀ i hr, hu i hr]

/-- The last time is submersive where its differential is not zero. -/
theorem exists_profileDeriv_eq_last {q : (Fin (d + 1) → ℝ) × P} {u : Fin (d + 1) → ℝ}
    (hu : profileDeriv L μ B q u (Fin.last d) ≠ 0) (w : Fin (d + 1) → ℝ) :
    ∃ v, ∀ r', Fin.last d ≤ r' → profileDeriv L μ B q v r' = w r' :=
  exists_profileDeriv_eq (fun _ ↦ ⟨0, fun i hi ↦ absurd hi (Fin.castSucc_lt_last i).not_ge⟩)
    (fun i hi ↦ absurd hi (Fin.castSucc_lt_last i).not_ge) hu w

/-- The last time of a model is smooth along fibres. -/
theorem isSmoothAlongFibres_profileTimes (hμ : IsSmoothAlongFibres μ univ) :
    IsSmoothAlongFibres (fun q ↦ (Patches.markPoint 0 q.1, profileTimes L μ B q)) univ := by
  have hL : IsSmoothAlongFibres (fun q : (Fin (d + 1) → ℝ) × P ↦ L q.2 q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (Fin (d + 1) → ℝ) × ((Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ)) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) L.continuous univ
  have hB : IsSmoothAlongFibres (fun q : (Fin (d + 1) → ℝ) × P ↦ B q.2 q.1 q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (Fin (d + 1) → ℝ) × ((Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) →L[ℝ] ℝ) ↦
        z.2 z.1 z.1)
      ((contDiff_snd.clm_apply contDiff_fst).clm_apply contDiff_fst) B.continuous univ
  let g : (Fin (d + 1) → ℝ) × (Fin d → ℝ) × ℝ →
      (Fin (d + 1 + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    fun z ↦ (Patches.markPoint 0 z.1, Fin.snoc z.2.1 z.2.2)
  have hg : ContDiff ℝ ∞ g := by
    refine ((Patches.contDiff_markPoint 0).comp contDiff_fst).prodMk (contDiff_pi.2 fun r ↦ ?_)
    cases r using Fin.lastCases with
    | last => simpa [Function.comp_def] using contDiff_snd.comp contDiff_snd
    | cast i =>
      simpa [Function.comp_def] using
        (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  exact ((IsSmoothAlongFibres.of_contDiff (P := P) (U := univ) contDiff_id).prodMk
    (hL.prodMk ((hμ.comp hL isOpen_univ isOpen_univ (mapsTo_univ _ _)).add hB))).comp_contDiff hg
      isOpen_univ

/-- The derivative of the points of a model along the fibre. -/
theorem hasFDerivAt_profileParam (hμ : IsSmoothAlongFibres μ univ)
    (q : (Fin (d + 1) → ℝ) × P) :
    HasFDerivAt (fun v ↦ (Patches.markPoint 0 v, profileTimes L μ B (v, q.2)))
      ((fderiv ℝ (Patches.markPoint 0) q.1).prod (profileDeriv L μ B q)) q.1 := by
  refine (((Patches.contDiff_markPoint 0).differentiable (by simp)) q.1).hasFDerivAt.prodMk
    (hasFDerivAt_pi.2 fun r ↦ ?_)
  cases r using Fin.lastCases with
  | last =>
    simp only [profileTimes_last, Fin.snoc_last]
    exact ((hμ.hasFDerivAt (mem_univ (L q.2 q.1, q.2))).comp q.1 (L q.2).hasFDerivAt).add
      (((B q.2).hasFDerivAt.clm_apply (hasFDerivAt_id q.1)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [add_comm]))
  | cast i =>
    simp only [profileTimes_castSucc, Fin.snoc_castSucc]
    exact ((ContinuousLinearMap.proj i).comp (L q.2)).hasFDerivAt

variable (L μ B) in
/-- The points of a model over the intervals: one patch of the given colour, or none without
one. -/
abbrev profilePatches {k : Fin (d + 1) → ℕ} (D : MovingGrid P k)
    (F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ) (o : Option (Fin m)) :
    Patches P (d + 1) m where
  num := o.toList.length
  coords := d + 1 + 1
  label := o.toList.get
  dom _ := {q | profileTimes L μ B q ∈ D.span q.2}
  param _ q := (Patches.markPoint 0 q.1, profileTimes L μ B q)
  frame _ := F

/-- The conditions on intervals, rows, profile, form and frames: the form vanishes at no nonzero
vector of the kernel of the rows and, when a colour is given, at points over the box the times
from each direction on are submersive over its intervals. -/
structure IsProfileModel {k : Fin (d + 1) → ℕ} (D : MovingGrid P k) (L : Rows P d)
    (μ : (Fin d → ℝ) × P → ℝ) (B : Forms P d)
    (F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ) (o : Option (Fin m)) : Prop where
  /-- The profile is smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- The form is nondegenerate on the kernel of the rows. -/
  nondeg : ∀ p u, L p u = 0 → B p u u = 0 → u = 0
  /-- The frames are continuous on the region. -/
  continuousOn_frame : ContinuousOn F {q | profileTimes L μ B q ∈ D.span q.2}
  /-- The frames are independent. -/
  frame_indep : ∀ q, profileTimes L μ B q ∈ D.span q.2 → LinearIndependent ℝ (F q)
  /-- The times from a direction on are submersive over its intervals. -/
  regular : o.isSome → ∀ q, profileTimes L μ B q ∈ D.span q.2 → ∀ r j,
    profileTimes L μ B q r ∈ Icc (D.lo r j q.2) (D.hi r j q.2) →
      ∀ w : Fin (d + 1) → ℝ, ∃ v, ∀ r', r ≤ r' → profileDeriv L μ B q v r' = w r'

namespace IsProfileModel

variable {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ} {o : Option (Fin m)}
  (h : IsProfileModel D L μ B F o)
include h

/-- The times are continuous. -/
theorem continuous_profileTimes : Continuous (profileTimes L μ B) :=
  continuous_snd.comp
    (continuousOn_univ.1 (isSmoothAlongFibres_profileTimes (L := L) (B := B) h.smooth).continuousOn)

/-- The region of the model is open. -/
theorem isOpen_dom : IsOpen {q | profileTimes L μ B q ∈ D.span q.2} := by
  rw [show {q : (Fin (d + 1) → ℝ) × P | profileTimes L μ B q ∈ D.span q.2} =
      ⋂ r, {q | profileTimes L μ B q r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last (k r)) q.2)} from
    Set.ext fun q ↦ (mem_iInter (s := fun r : Fin (d + 1) ↦ {q : (Fin (d + 1) → ℝ) × P |
      profileTimes L μ B q r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last (k r)) q.2)})).symm]
  refine isOpen_iInter_of_finite fun r ↦ ?_
  have hc : Continuous fun q ↦ profileTimes L μ B q r :=
    (continuous_apply r).comp h.continuous_profileTimes
  exact (isOpen_lt ((D.lo r 0).continuous.comp continuous_snd) hc).inter
    (isOpen_lt hc ((D.hi r _).continuous.comp continuous_snd))

/-- Points over a compact set of times and parameters are bounded: on unit vectors the row and the
form do not vanish together. -/
theorem exists_norm_le {K : Set ((Fin (d + 1) → ℝ) × P)} (hK : IsCompact K) :
    ∃ R, ∀ q, (profileTimes L μ B q, q.2) ∈ K → ‖q.1‖ ≤ R := by
  have hP : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  obtain ⟨a, ha⟩ := (hK.image (f := fun y : (Fin (d + 1) → ℝ) × P ↦ ‖Fin.init y.1‖)
    (by fun_prop)).bddAbove
  obtain ⟨b, hb⟩ := (hK.image (f := fun y : (Fin (d + 1) → ℝ) × P ↦
    |y.1 (Fin.last d) - μ (Fin.init y.1, y.2)|) (by fun_prop)).bddAbove
  let f : (Fin (d + 1) → ℝ) × P → ℝ := fun z ↦ max ‖L z.2 z.1‖ |B z.2 z.1 z.1|
  have hf : Continuous f := by fun_prop
  obtain ⟨δ, hδ, hδf⟩ := ((isCompact_sphere (0 : Fin (d + 1) → ℝ) 1).prod hP).exists_forall_le'
    hf.continuousOn (a := 0) fun z hz ↦ by
      by_contra hle
      have h₁ : L z.2 z.1 = 0 :=
        norm_le_zero_iff.1 ((le_max_left _ _).trans (not_lt.1 hle))
      have h₂ : B z.2 z.1 z.1 = 0 :=
        abs_nonpos_iff.1 ((le_max_right _ _).trans (not_lt.1 hle))
      exact one_ne_zero <| (mem_sphere_zero_iff_norm.1 hz.1).symm.trans
        (by rw [h.nondeg _ _ h₁ h₂, norm_zero])
  refine ⟨max 1 (max (a / δ) (b / δ)), fun q hq ↦ ?_⟩
  rcases le_or_gt ‖q.1‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  have hr : 0 < ‖q.1‖ := one_pos.trans h1
  have hla : ‖L q.2 q.1‖ ≤ a := by
    have := ha ⟨_, hq, rfl⟩
    simpa [profileTimes] using this
  have hlb : |B q.2 q.1 q.1| ≤ b := by
    have := hb ⟨_, hq, rfl⟩
    simpa [profileTimes, profileLast] using this
  have hmem : (‖q.1‖⁻¹ • q.1, q.2) ∈ Metric.sphere (0 : Fin (d + 1) → ℝ) 1 ×ˢ (Prod.snd '' K) :=
    ⟨by simp [norm_smul, inv_mul_cancel₀ hr.ne'], ⟨_, hq, rfl⟩⟩
  rcases le_max_iff.1 (hδf _ hmem) with hl | hl
  · simp only [map_smul, norm_smul, norm_inv, norm_norm] at hl
    rw [le_inv_mul_iff₀ hr] at hl
    exact le_max_of_le_right (le_max_of_le_left ((le_div_iff₀ hδ).2 (hl.trans hla)))
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_norm] at hl
    rw [le_inv_mul_iff₀ hr, le_inv_mul_iff₀ hr] at hl
    refine le_max_of_le_right (le_max_of_le_right ((le_div_iff₀ hδ).2 ?_))
    exact le_trans (le_mul_of_one_le_left (by positivity) h1.le) (hl.trans hlb)

/-- **The patch of a model is placed.** -/
theorem isPlaced [T2Space P] : (profilePatches L μ B D F o).IsPlaced D where
  isOpen _ := h.isOpen_dom
  smooth _ := (isSmoothAlongFibres_profileTimes h.smooth).mono (subset_univ _)
  continuousOn_frame _ := h.continuousOn_frame
  inj {_ i i' _ _} _ _ e :=
    ⟨(Sites.subsingleton_toList o).elim i i', (Patches.markPoint_eq_iff.1 (congrArg Prod.fst e)).2⟩
  injective_deriv {i q} _ := by
    intro v w e
    rw [show (profilePatches L μ B D F o).deriv i q = _ from
      (hasFDerivAt_profileParam h.smooth q).fderiv] at e
    exact Patches.injective_fderiv_markPoint 0 q.1 (congrArg Prod.fst e :)
  frame_indep {_ q} hq := h.frame_indep q hq
  mem_span hq := hq
  proper i K hK hKbox := by
    obtain ⟨R, hR⟩ := h.exists_norm_le hK
    refine ((isCompact_closedBall (0 : Fin (d + 1) → ℝ) R).prod
      (hK.image continuous_snd)).of_isClosed_subset ?_
      fun q hq ↦ ⟨mem_closedBall_zero_iff.2 (hR q hq.2), ⟨_, hq.2, rfl⟩⟩
    rw [show {q | q ∈ (profilePatches L μ B D F o).dom i ∧
        ((profilePatches L μ B D F o).time i q, q.2) ∈ K} =
        (fun q ↦ (profileTimes L μ B q, q.2)) ⁻¹' K from
      Set.ext fun q ↦ ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hKbox _ hq, hq⟩⟩]
    exact hK.isClosed.preimage (h.continuous_profileTimes.prodMk continuous_snd)
  bounded i := (Metric.isBounded_closedBall (x := (0 : Fin (d + 1 + 1) → ℝ))
      (r := 0 + Real.pi)).subset <| by
    rintro _ ⟨q, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    simpa using Patches.norm_markPoint_le 0 q.1
  regular {i q} hq r j hrj w := by
    have hsome : o.isSome := by
      cases o
      · exact i.elim0
      · rfl
    obtain ⟨v, hv⟩ := h.regular hsome q hq r j hrj w
    refine ⟨v, fun r' hr' ↦ ?_⟩
    rw [show (profilePatches L μ B D F o).deriv i q = _ from
      (hasFDerivAt_profileParam h.smooth q).fderiv]
    exact hv r' hr'

omit h

/-- A model read along maps of vertices and of colours is a model. -/
theorem reindex (h : IsProfileModel D L μ B F o) {m' : ℕ} {o' : Option (Fin m')}
    {k' : Fin (d + 1) → ℕ} (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))
    (ho : o'.isSome → o.isSome) : IsProfileModel (D.reindex θ) L μ B F o' where
  smooth := h.smooth
  nondeg := h.nondeg
  continuousOn_frame := h.continuousOn_frame.mono fun q hq ↦ D.span_reindex_subset θ q.2 hq
  frame_indep q hq := h.frame_indep q (D.span_reindex_subset θ q.2 hq)
  regular ho' q hq r j hj :=
    h.regular (ho ho') q (D.span_reindex_subset θ q.2 hq) r (θ r j) hj

end IsProfileModel

end CobordismGeneral.Generation
