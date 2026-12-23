/-
Other times on the ends of a smooth disoriented surface.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Paste

/-!
# Other times on the ends of a smooth disoriented surface

The intervals of the ends of a smooth disoriented surface may be traversed at other speeds.  Near
the marks this makes given functions which define the seams grow or fall with speed one along them,
so that two surfaces with a common end agree there.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_time`: times with speed one at the marks.
* `ClarkMorrisonWalker.SmoothCobordism.retime`: the surface with other times on its ends.
-/

open Set Function Topology Module Manifold Sum Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Curve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {d : Khovanov.DisorientedManifold (𝓡∂ 2) X}

/-- A function that defines the seam at all points close to a seam point defines it there. -/
theorem isDefiningFunction_of_defines {φ : X → ℝ} {x : X} (h : d.Defines φ x) (hx : x ∈ d.seam) :
    IsDefiningFunction d φ x := by
  obtain ⟨U, hU, hs, h0, -, hfr, -⟩ := h
  exact ⟨hx, hs.contMDiffAt hU, Filter.mem_of_superset hU h0, hfr x (mem_of_mem_nhds hU) hx⟩

/-- A function which defines the seam grows along a curve to the side of the fringe. -/
theorem IsDefiningFunction.exists_hasDerivWithinAt {φ : X → ℝ} {γ : ℝ → X} {t₀ : ℝ} {b : Bool}
    (hφ : IsDefiningFunction d φ (γ t₀))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t₀)
    (h : PointsToSide d (γ t₀) (curveVelocity γ t₀) b) :
    ∃ c, 0 < c ∧ HasDerivWithinAt (fun t => (if b then 1 else -1) * φ (γ t)) c (Icc 0 1) t₀ := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (γ t₀)
  let v : EuclideanSpace ℝ (Fin 2) := curveVelocity γ t₀
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t₀
  have hm : HasFDerivWithinAt (φ ∘ γ) (D.comp L) (Icc 0 1) t₀ :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivAt.comp_hasMFDerivWithinAt t₀
      (hφ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt hγ.hasMFDerivWithinAt)
  have hd : HasDerivWithinAt (φ ∘ γ) (D v) (Icc 0 1) t₀ := hm.hasDerivWithinAt
  refine ⟨_, ?_, hd.const_mul _⟩
  obtain ⟨hx, hv⟩ := h
  rw [hφ.fringe_eq] at hv
  have h1 : 0 < D (if b then v else -v) := hv
  cases b
  · simpa using h1
  · simpa using h1

/-- A multiple of a vector to a side of the seam points to this side. -/
theorem PointsToSide.smul {x : X} {v : EuclideanSpace ℝ (Fin 2)} {b : Bool}
    (h : PointsToSide d x v b) {c : ℝ} (hc : 0 < c) : PointsToSide d x (c • v) b := by
  obtain ⟨hx, hv⟩ := h
  obtain ⟨φ, hφ⟩ := exists_isDefiningFunction hx
  refine ⟨hx, ?_⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x
  rw [hφ.fringe_eq] at hv ⊢
  have h1 : 0 < D (if b then v else -v) := hv
  show 0 < D (if b then c • v else -(c • v))
  have h2 := mul_pos hc h1
  cases b
  · simpa using h2
  · simpa using h2

/-- A multiple of a vector along the boundary has the same direction. -/
theorem DirectedAlong.smul {x : X} {v : EuclideanSpace ℝ (Fin 2)} {b : Bool}
    (h : DirectedAlong d x v b) {c : ℝ} (hc : 0 < c) : DirectedAlong d x (c • v) b := by
  obtain ⟨hx, e, he0, he1, hb⟩ := h
  let w : Fin 2 → ℝˣ := ![1, Units.mk0 c hc.ne']
  refine ⟨hx, e.unitsSMul w, ?_, ?_, ?_⟩
  · rw [Basis.unitsSMul_apply, show w 0 = 1 from rfl, one_smul]
    exact he0
  · rw [Basis.unitsSMul_apply, he1]
    rfl
  · have h1 (k : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
        ((e.unitsSMul w).reindex k).orientation = (e.reindex k).orientation := by
      rw [Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_unitsSMul]
      congr 1
      refine Module.Ray.units_smul_of_pos _ ?_ _
      simp [w, hc]
    rw [h1]
    exact hb

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The velocity of a curve traversed at other times. -/
theorem curveVelocity_comp_time {γ : ℝ → X} {θ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) (θ t)) (hθ : DifferentiableAt ℝ θ t)
    (hm : MapsTo θ (Icc 0 1) (Icc 0 1)) :
    (curveVelocity (fun s => γ (θ s)) t : EuclideanSpace ℝ (Fin 2)) =
      deriv θ t • (curveVelocity γ (θ t) : EuclideanSpace ℝ (Fin 2)) := by
  have h1 := hγ.hasMFDerivWithinAt.comp t
    hθ.hasDerivAt.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt hm
  have h2 := h1.mfderivWithin (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) (θ t)
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  show L ((1 : ℝ) • deriv θ t) = deriv θ t • L 1
  rw [← map_smul, one_smul, smul_eq_mul, mul_one]

end Curve

/-- A function that grows at the start of a segment agrees there with a smooth function on the
line, which is nonnegative on a shorter segment. -/
theorem exists_contDiff_nonneg {f : ℝ → ℝ} {c η : ℝ} (hη : 0 < η)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 η)) (h0 : f 0 = 0) (hd : HasDerivWithinAt f c (Icc 0 η) 0)
    (hc : 0 < c) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧
      ∃ ε, 0 < ε ∧ ∀ t ∈ Icc 0 ε, 0 ≤ ρ t ∧ ρ t = f t := by
  obtain ⟨ρ, hρ, hρf⟩ := Skein.KRel.exists_contDiff_extension_Icc hη hf
  have h1 : DifferentiableAt ℝ ρ 0 := hρ.differentiable (by simp) 0
  have h2 : deriv ρ 0 = c := (uniqueDiffOn_Icc hη 0 (left_mem_Icc.2 hη.le)).eq_deriv _
    (h1.hasDerivAt.hasDerivWithinAt.congr (fun t ht => (hρf t ht).symm)
      (hρf 0 (left_mem_Icc.2 hη.le)).symm) hd
  have h3 : ρ 0 = 0 := (hρf 0 (left_mem_Icc.2 hη.le)).trans h0
  have h4 := MonotoneInterpolation.eventually_pos_of_deriv_pos h1 h3 (h2 ▸ hc)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h4
  refine ⟨ρ, hρ, h3, (h2 ▸ hc).ne', min ε η, lt_min hε hη, fun t ht => ⟨?_, hρf t ⟨ht.1,
    ht.2.trans (min_le_right _ _)⟩⟩⟩
  rcases ht.1.eq_or_lt with rfl | hpos
  · exact h3.ge
  · exact (hsub ⟨hpos, ht.2.trans (min_le_left _ _)⟩).le

/-- A change of time which keeps the two ends maps the segment to itself. -/
theorem mapsTo_time {θ : ℝ → ℝ} (hθ : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    MapsTo θ (Icc 0 1) (Icc 0 1) := fun t ht => by
  have h := (strictMono_of_deriv_pos hθ).monotone
  exact ⟨h0.symm.trans_le (h ht.1), (h ht.2).trans_eq h1⟩

/-- A change of time which keeps the two ends is a bijection of the inner times. -/
theorem bijOn_time {θ : ℝ → ℝ} (hc : Continuous θ) (hθ : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0)
    (h1 : θ 1 = 1) : BijOn θ (Ioo 0 1) (Ioo 0 1) := by
  have h := strictMono_of_deriv_pos hθ
  refine ⟨fun t ht => ⟨h0.symm.trans_lt (h ht.1), (h ht.2).trans_eq h1⟩, h.injective.injOn,
    fun s hs => ?_⟩
  have h2 := intermediate_value_Ioo zero_le_one hc.continuousOn (a := 0) (b := 1) (f := θ)
  rw [h0, h1] at h2
  exact h2 hs

namespace SmoothCobordism

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

theorem pointsToSide_start_of_eq (i : EndInterval S T) {t : ℝ} (ht : t = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v = curveVelocity (M.interval i) t) :
    PointsToSide M.disorientation (M.interval i t) v i.start.2 := by
  subst ht hv
  exact M.pointsToSide_start i

theorem pointsToSide_finish_of_eq (i : EndInterval S T) {t : ℝ} (ht : t = 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v = -(curveVelocity (M.interval i) t :)) :
    PointsToSide M.disorientation (M.interval i t) v i.finish.2 := by
  subst ht hv
  exact M.pointsToSide_finish i

/-- **Times with speed one at the marks.**  The times of an interval of the ends are changed so that
given functions which define the seams at the marks grow or fall with speed one at both its ends. -/
theorem exists_time {φ : EndMark S T → M.carrier → ℝ}
    (hφ : ∀ m, M.disorientation.Defines (φ m) (M.mark m)) (i : EndInterval S T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        φ i.start.1 (M.interval i (θ t)) = (if i.start.2 then t else -t) ∧
        φ i.finish.1 (M.interval i (θ (1 - t))) = (if i.finish.2 then t else -t) := by
  -- the function at one end, in the time from this end
  have key : ∀ (m : EndMark S T) (b : Bool) (γ : ℝ → M.carrier),
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) → γ 0 = M.mark m →
      PointsToSide M.disorientation (γ 0) (curveVelocity γ 0) b →
      ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧ ∃ ε, 0 < ε ∧ ∀ t ∈ Icc 0 ε,
        0 ≤ ρ t ∧ ρ t = (if b then 1 else -1) * φ m (γ t) := by
    intro m b γ hγ hm hb
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 := isDefiningFunction_of_defines (hφ m) (M.mark_mem_seam m)
    rw [← hm] at h1
    obtain ⟨c, hc, hd⟩ := h1.exists_hasDerivWithinAt (hγ.mdifferentiableOn (by simp) 0 h0) hb
    obtain ⟨U, hU, hs, -⟩ := hφ m
    rw [← hm] at hU
    have h2 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ U := by
      rw [← nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
      exact (hγ 0 h0).continuousWithinAt.eventually hU
    obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h2
    have hη' : 0 < min η 1 := lt_min hη one_pos
    have h3 : Icc 0 (min η 1) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_right _ _)
    refine exists_contDiff_nonneg hη' ?_ ?_ (hd.mono h3) hc
    · exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1 (hs.comp (hγ.mono h3) fun t ht =>
        hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩))
    · exact mul_eq_zero_of_right _ (h1.eq_zero_iff.self_of_nhds.2 h1.mem_seam)
  have hγ := M.contMDiffOn_interval i
  obtain ⟨ρ₀, hρ₀, h₀, hd₀, ε₀, hε₀, hf₀⟩ := key i.start.1 i.start.2 (M.interval i) hγ
    (M.interval_zero i) (M.pointsToSide_start i)
  -- the interval backwards
  have ha : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hv := curveVelocity_comp_time (γ := M.interval i) (θ := fun t => 1 - t) (t := 0)
    (left_mem_Icc.2 zero_le_one) (hγ.mdifferentiableOn (by simp) _ (by simp))
    (ha.differentiable (by simp) 0) hm
  obtain ⟨ρ₁, hρ₁, h₁, hd₁, ε₁, hε₁, hf₁⟩ := key i.finish.1 i.finish.2
    (fun t => M.interval i (1 - t)) (hγ.comp ha.contMDiff.contMDiffOn hm)
    ((congrArg _ (sub_zero 1)).trans (M.interval_one i)) (M.pointsToSide_finish_of_eq i
      (sub_zero 1) (hv.trans (by rw [deriv_const_sub, deriv_id'', neg_one_smul])))
  obtain ⟨θ, ε, hε, hθ, hθd, hθ0, hθ1, h⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends (lt_min hε₀ hε₁) hρ₀ hρ₁ h₀ h₁
      (fun t ht => (hf₀ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1)
      (fun t ht => (hf₁ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1) hd₀ hd₁
  refine ⟨θ, hθ, hθd, hθ0, hθ1, ?_⟩
  filter_upwards [Icc_mem_nhdsGE hε] with t ht
  obtain ⟨h2, h3, h4, h5⟩ := h t ht
  have h6 := (hf₀ _ ⟨h2.1, h2.2.trans (min_le_left _ _)⟩).2
  have h7 := (hf₁ _ ⟨h4.1, h4.2.trans (min_le_right _ _)⟩).2
  rw [h3] at h6
  rw [h5, sub_sub_cancel] at h7
  constructor
  · split_ifs at h6 ⊢ <;> linarith
  · split_ifs at h7 ⊢ <;> linarith

theorem curveVelocity_retime (i : EndInterval S T) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0) (h1 : θ 1 = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (fun s => M.interval i (θ s)) t : EuclideanSpace ℝ (Fin 2)) =
      deriv θ t • (curveVelocity (M.interval i) (θ t) : EuclideanSpace ℝ (Fin 2)) :=
  have hm := mapsTo_time hd h0 h1
  curveVelocity_comp_time ht ((M.contMDiffOn_interval i).mdifferentiableOn (by simp) _ (hm ht))
    (hθ.differentiable (by simp) t) hm

/-- **The surface with other times on the intervals of its ends.** -/
def retime (θ : EndInterval S T → ℝ → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hd : ∀ i t, 0 < deriv (θ i) t) (h0 : ∀ i, θ i 0 = 0) (h1 : ∀ i, θ i 1 = 1) :
    SmoothCobordism S T where
  carrier := M.carrier
  disorientation := M.disorientation
  dots := M.dots
  mark := M.mark
  circle := M.circle
  interval i t := M.interval i (θ i t)
  contMDiff_circle := M.contMDiff_circle
  contMDiffOn_interval i := (M.contMDiffOn_interval i).comp (hθ i).contMDiff.contMDiffOn
    (mapsTo_time (hd i) (h0 i) (h1 i))
  interval_zero i := (congrArg _ (h0 i)).trans (M.interval_zero i)
  interval_one i := (congrArg _ (h1 i)).trans (M.interval_one i)
  bijOn_boundary := by
    have h (i) := bijOn_time (hθ i).continuous (hd i) (h0 i) (h1 i)
    let e : EndInterval S T × Ioo (0 : ℝ) 1 → EndInterval S T × Ioo (0 : ℝ) 1 := fun p =>
      (p.1, ⟨θ p.1 p.2, (h p.1).mapsTo p.2.2⟩)
    have he : Bijective e := by
      refine ⟨?_, fun ⟨i, s, hs⟩ => ?_⟩
      · rintro ⟨i, t⟩ ⟨i', t'⟩ heq
        obtain rfl : i = i' := congrArg Prod.fst heq
        exact Prod.ext rfl (Subtype.ext ((h i).injOn t.2 t'.2
          (congrArg (fun p : EndInterval S T × Ioo (0 : ℝ) 1 => (p.2 : ℝ)) heq)))
      · obtain ⟨t, ht, rfl⟩ := (h i).surjOn hs
        exact ⟨(i, ⟨t, ht⟩), rfl⟩
    have h2 := M.bijOn_boundary.comp (bijOn_univ.2 (Sum.map_bijective.2
      ⟨bijective_id (α := EndMark S T), Sum.map_bijective.2
        ⟨bijective_id (α := (S.Circle ⊕ T.Circle) × Circle), he⟩⟩))
    refine h2.congr fun x _ => ?_
    rcases x with m | p | p <;> rfl
  directedAlong_circle := M.directedAlong_circle
  directedAlong_interval i t ht := by
    have h := M.curveVelocity_retime i (hθ i) (hd i) (h0 i) (h1 i) (Ioo_subset_Icc_self ht)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => DirectedAlong M.disorientation
      (M.interval i (θ i t)) v i.isRight) h).mpr ((M.directedAlong_interval i _
        ((bijOn_time (hθ i).continuous (hd i) (h0 i) (h1 i)).mapsTo ht)).smul (hd i t))
  pointsToSide_start i := by
    have h := M.curveVelocity_retime i (hθ i) (hd i) (h0 i) (h1 i) (left_mem_Icc.2 zero_le_one)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => PointsToSide M.disorientation
      (M.interval i (θ i 0)) v i.start.2) h).mpr
        ((M.pointsToSide_start_of_eq i (h0 i) rfl).smul (hd i 0))
  pointsToSide_finish i := by
    have h := M.curveVelocity_retime i (hθ i) (hd i) (h0 i) (h1 i) (right_mem_Icc.2 zero_le_one)
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => PointsToSide M.disorientation
      (M.interval i (θ i 1)) v i.finish.2) ((congrArg Neg.neg h).trans (smul_neg _ _).symm)).mpr
        ((M.pointsToSide_finish_of_eq i (h1 i) rfl).smul (hd i 1))

end SmoothCobordism

end ClarkMorrisonWalker
