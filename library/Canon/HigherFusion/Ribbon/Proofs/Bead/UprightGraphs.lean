import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.HigherFusion.Ribbon.Proofs.BeadCrossing
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.TangleGeneral.Continuous.Proofs.MovedMember

/-!
# Upright points of families of labelled curves in space

A plane without the vertical vector has a normal which is not horizontal: the vertical vector
minus its projection.  So at a point with an upright label the curves of a family are graphs over
the last time, and along the curve the upward direction is that of growing last time.

## Main definitions

* `HigherFusion.Bead.uprightVector P`: the vertical vector minus its projection to `P`.
* `HigherFusion.Bead.IsCrossingUp c μ`: the height passes the middles upwards along the last time.

## Main results

* `HigherFusion.Bead.exists_uprightGraph`: the graphs, smooth along the fibres.
* `HigherFusion.Bead.isPassingUp_iff_isCrossingUp`: passing upwards at upright points.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- The vertical vector minus its projection to a plane. -/
def uprightVector (P : Plane 2 1) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) :=
  verticalVector - P.1 verticalVector

/-- It vanishes exactly when the plane contains the vertical vector. -/
theorem uprightVector_ne_zero {P : Plane 2 1} (h : P.1 verticalVector ≠ verticalVector) :
    uprightVector P ≠ 0 :=
  sub_ne_zero.2 h.symm

/-- The inner product with the vertical vector is the last coordinate. -/
theorem inner_verticalVector (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))) :
    inner ℝ v verticalVector = v (.inr 2) := by
  simp [verticalVector, EuclideanSpace.inner_single_right]

/-- Its last coordinate is the square of its length. -/
theorem uprightVector_apply_last (P : Plane 2 1) :
    uprightVector P (.inr 2) = ‖uprightVector P‖ ^ 2 := by
  have h : inner ℝ (uprightVector P) (P.1 verticalVector) = 0 := by
    rw [← inner_plane_apply, uprightVector, plane_apply_sub, inner_zero_left]
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => arg 3; rw [uprightVector]
  rw [inner_sub_right, h, sub_zero, inner_verticalVector]

variable {S : Type} [TopologicalSpace S]

/-- Labels constant at the base plane are upright. -/
theorem isUpright_of_const {z : PathSpace (beadPlane S)}
    (hz : z.1.2 = ContinuousMap.const I (basePoint 0 2 1)) : IsUpright z := fun τ h ↦ by
  rw [hz] at h
  exact verticalVector_ne_zero (h.symm.trans basePoint_apply_verticalVector)

variable {P : Type} [TopologicalSpace P] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane 2 1)} {K : Fin (2 + 1) → ℕ} {v : P → TangMember π K}

/-- The vectors of the times without heights. -/
abbrev GraphSpace : Type := (Fin 0 → ℝ) × (Fin (2 + 1) → ℝ)

/-- The last time, as a form. -/
def lastTime : GraphSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 + 1) ↦ ℝ) 2).comp
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (2 + 1) → ℝ))

/-- **Families of graphs over the last time.** Near a point with a path of planes that starts
upright a family of labelled curves consists of the values of one section, smooth along the
fibres, whose derivative is normal to the start of the path. -/
theorem exists_uprightGraph (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace π} (hz : (v s).label e = some z)
    (hup : (z.1.2 0).1 verticalVector ≠ verticalVector) :
    ∃ (O : Set (ℝ × P)) (W : Set (Canon.Bordism.Ambient (2 + 1) × P))
      (ρ : ℝ × P → GraphSpace),
      IsOpen O ∧ IsOpen W ∧ (e, s) ∈ W ∧ IsSmoothAlongFibres ρ O ∧
      (∀ q ∈ O, inclLinear (2 + 1) 0 (ρ q) ∈ (v q.2).base.union ∧ lastTime (ρ q) = q.1) ∧
      (∀ q ∈ W, q.1 ∈ (v q.2).base.union →
        (q.1.2 2, q.2) ∈ O ∧ inclLinear (2 + 1) 0 (ρ (q.1.2 2, q.2)) = q.1) ∧
      (z.1.2 0).1 (toEuclid (2 + 1)
        (inclLinear (2 + 1) 0 (fibreDeriv ρ (e.2 2, s) 1))) = 0 := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  have he : e ∈ (v s).base.union := hv.mem_union hz
  obtain ⟨w, -, hwv⟩ := hv.exists_label
  have hadm : IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v s).base.union e)) z.1.2 :=
    Option.some_injective _ ((hwv ⟨(e, s), he⟩).1.symm.trans hz) ▸ (hwv ⟨(e, s), he⟩).2
  set q₀ : GraphSpace × P := (projLinear (2 + 1) 0 e, s)
  have hq₀ : paramIncl 0 q₀ = (e, s) :=
    paramIncl_projLinear (hM.eq_zero (e, s) ((hpart e s).2 he))
  have hq₀S : q₀ ∈ paramIncl 0 ⁻¹' G.part 0 := by
    rw [mem_preimage, hq₀]
    exact (hpart e s).2 he
  have hspan : Submodule.span ℝ (tangentConeAt ℝ (v s).base.union e) =
      (Submodule.span ℝ (tangentConeAt ℝ {x | (x, q₀.2) ∈ paramIncl 0 ⁻¹' G.part 0} q₀.1)).map
        (inclLinear (2 + 1) 0).toLinearMap := by
    rw [← paramTangent_paramIncl hM.eq_zero, hq₀, paramTangent, fibre_part_eq_union G hG s]
  -- a tangent vector whose last time is not zero
  obtain ⟨u, hu, hue⟩ := hadm.start_apply_eq_zero.1 (plane_apply_sub (z.1.2 0) verticalVector)
  rw [hspan] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  have hne : lastTime u' ≠ 0 := fun h ↦ by
    have h' : uprightVector (z.1.2 0) (.inr 2) = 0 := by
      rw [uprightVector, ← hue]
      exact h
    rw [uprightVector_apply_last] at h'
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (uprightVector_ne_zero hup)) h'
  obtain ⟨T, pr, O, W, ρ, hT, hpr, hprτ, hO, hW, hpW, hρ, hval, huniq⟩ :=
    hM.isFibrewiseSubmanifold.exists_graph_preserving hq₀S lastTime ⟨u', hu', hne⟩
  set a := lastTime (pr u' : GraphSpace)
  have ha : a ≠ 0 := by
    simp only [a, hprτ]
    exact hne
  let L : ℝ →L[ℝ] T := (ContinuousLinearMap.id ℝ ℝ).smulRight (a⁻¹ • pr u')
  have hτL : ∀ t, lastTime (L t : GraphSpace) = t := fun t ↦ by
    simp [L, a, show lastTime (pr u' : GraphSpace) ≠ 0 from ha]
  have hLτ : ∀ y : T, L (lastTime (y : GraphSpace)) = y := fun y ↦ by
    obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one hT
      (show pr u' ≠ 0 from fun h ↦ ha (by simp [a, h])) y
    simp [L, a, smul_smul, show lastTime (pr u' : GraphSpace) ≠ 0 from ha]
  have hLpr : ∀ x : GraphSpace, L (lastTime x) = pr x := fun x ↦ by rw [← hprτ x, hLτ]
  let π₀ : Canon.Bordism.Ambient (2 + 1) × P → GraphSpace × P :=
    fun q ↦ (projLinear (2 + 1) 0 q.1, q.2)
  have hπ₀ : Continuous π₀ :=
    ((projLinear (2 + 1) 0).continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨{q | (L q.1, q.2) ∈ O}, π₀ ⁻¹' W, fun q ↦ ρ (L q.1, q.2),
    hO.preimage (by fun_prop), hW.preimage hπ₀, hpW, hρ.comp_right hO L,
    fun q hq ↦ ⟨?_, ?_⟩, fun q hq hqS ↦ ?_, ?_⟩
  · have h := (hval _ hq).1
    change paramIncl 0 (ρ (L q.1, q.2), q.2) ∈ G.part 0 at h
    rw [paramIncl_eq] at h
    exact (hpart _ _).1 h
  · rw [← hprτ, (hval _ hq).2, hτL]
  · have hincl : paramIncl 0 (π₀ q) = q :=
      paramIncl_projLinear (hM.eq_zero q ((hpart _ _).2 hqS))
    obtain ⟨h₁, h₂⟩ := huniq (π₀ q) hq (show paramIncl 0 (π₀ q) ∈ G.part 0 by
      rw [hincl]; exact (hpart _ _).2 hqS)
    have hh : L (q.1.2 2) = pr (π₀ q).1 := hLpr (π₀ q).1
    refine ⟨show (L (q.1.2 2), q.2) ∈ O by rw [hh]; exact h₁, ?_⟩
    change inclLinear (2 + 1) 0 (ρ (L (q.1.2 2), q.2)) = q.1
    rw [hh, show ρ (pr (π₀ q).1, q.2) = (π₀ q).1 from h₂]
    exact (congrArg Prod.fst ((paramIncl_eq _).symm.trans hincl) :)
  · obtain ⟨hqO, -⟩ := huniq q₀ hpW hq₀S
    have hLe : L (e.2 2) = pr q₀.1 := hLpr q₀.1
    have hd : fibreDeriv (fun q : ℝ × P ↦ ρ (L q.1, q.2)) (e.2 2, s) 1 =
        fibreDeriv ρ (pr q₀.1, s) (L 1) := by
      have h : HasFDerivAt (fun t ↦ ρ (L t, s))
          ((fibreDeriv ρ (pr q₀.1, s)).comp L) (e.2 2) :=
        (hLe.symm ▸ hρ.hasFDerivAt hqO :
          HasFDerivAt (fun x ↦ ρ (x, s)) (fibreDeriv ρ (pr q₀.1, s)) (L (e.2 2))).comp _
            L.hasFDerivAt
      exact DFunLike.congr_fun h.fderiv 1
    rw [hd]
    refine hadm.start_apply_eq_zero.2 (Submodule.mem_map_of_mem ?_)
    rw [hspan]
    refine Submodule.mem_map_of_mem ?_
    rw [span_tangentConeAt_of_graph pr hpr hO hW hρ hval huniq hpW hq₀S]
    exact ⟨L 1, rfl⟩

/-- The height passes the middles upwards along the last time. -/
def IsCrossingUp (c : ℕ) (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → IsMiddle c z.1.1.2 →
    ∀ᶠ e' in 𝓝[μ.base.union] e, ∀ z', μ.label e' = some z' →
      (e'.2 2 < e.2 2 → z'.1.1.2 < z.1.1.2) ∧ (e.2 2 < e'.2 2 → z.1.1.2 < z'.1.1.2)

variable {v : P → TangMember (beadPlane S) K}

/-- The last coordinate, as a form on the Euclidean space of the times. -/
def lastCoordinate : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (.inr 2)

/-- **Along the curve the upward direction is that of growing last time.** -/
theorem eventually_sign_inner (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace (beadPlane S)}
    (hz : (v s).label e = some z) (hup : IsUpright z)
    {u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))} (hu : IsUpwardVector z.1.2 u) :
    ∀ᶠ e' in 𝓝[(v s).base.union] e,
      (inner ℝ (toEuclid (2 + 1) (e' - e)) u < 0 ↔ e'.2 2 < e.2 2) ∧
        (0 < inner ℝ (toEuclid (2 + 1) (e' - e)) u ↔ e.2 2 < e'.2 2) := by
  have hpos : 0 < (innerSL ℝ u) u * lastCoordinate u :=
    mul_pos (by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hu.ne_zero.1) 2) (by
      have h := hu.inner_verticalVector_pos hup
      rwa [inner_verticalVector] at h)
  filter_upwards [eventually_mul_pos hv hz hu (innerSL ℝ u).hasFDerivAt
    lastCoordinate.hasFDerivAt hpos] with e' he'
  have hi : (innerSL ℝ u) (toEuclid (2 + 1) e') - (innerSL ℝ u) (toEuclid (2 + 1) e) =
      inner ℝ (toEuclid (2 + 1) (e' - e)) u := by
    rw [← map_sub, ← map_sub, innerSL_apply_apply, real_inner_comm]
  have hl : lastCoordinate (toEuclid (2 + 1) e') - lastCoordinate (toEuclid (2 + 1) e) =
      e'.2 2 - e.2 2 := rfl
  rw [hi, hl] at he'
  by_cases hne : e' = e
  · simp [hne]
  rcases mul_pos_iff.1 (he' hne) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨iff_of_false h₁.not_gt (sub_pos.1 h₂).not_gt, iff_of_true h₁ (sub_pos.1 h₂)⟩
  · exact ⟨iff_of_true h₁ (sub_neg.1 h₂), iff_of_false h₁.not_gt (sub_neg.1 h₂).not_gt⟩

/-- **At upright middles passing upwards is crossing upwards along the last time.** -/
theorem isPassingUp_iff_isCrossingUp {c : ℕ} (hv : IsTangFamily v) {s : P}
    (hup : IsUprightAtBeads c (v s)) : IsPassingUp c (v s) ↔ IsCrossingUp c (v s) := by
  refine ⟨fun h e z hz hm ↦ ?_, fun h e z hz hm u hu ↦ ?_⟩
  · have hu := (hup e z hz hm).isUpwardVector
    filter_upwards [h e z hz hm _ hu, eventually_sign_inner hv hz (hup e z hz hm) hu]
      with e' he' hs z' hz'
    exact ⟨fun ht ↦ (he' z' hz').1 (hs.1.2 ht), fun ht ↦ (he' z' hz').2 (hs.2.2 ht)⟩
  · filter_upwards [h e z hz hm, eventually_sign_inner hv hz (hup e z hz hm) hu]
      with e' he' hs z' hz'
    exact ⟨fun ht ↦ (he' z' hz').1 (hs.1.1 ht), fun ht ↦ (he' z' hz').2 (hs.2.1 ht)⟩

end HigherFusion.Bead

end
