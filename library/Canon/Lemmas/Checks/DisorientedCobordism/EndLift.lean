/-
The ends of a disoriented surface in the surface cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks
import Canon.Lemmas.Checks.DisorientedCobordism.Sides
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.OrientationCover.Covering

/-!
# The ends in the surface cut open

The intervals and circles of the ends of a smooth disoriented surface lift to the surface cut open
along its seams.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_intervalLift`: the lifts of the intervals.
* `ClarkMorrisonWalker.SmoothCobordism.exists_circleLift`: the lifts of the circles.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- The points of the surface cut open are determined by their images off the seams. -/
theorem eq_of_proj_eq {x y : M.piece.Surface}
    (h : Cover.proj (M.piece.val x) = Cover.proj (M.piece.val y))
    (hs : Cover.proj (M.piece.val x) ∉ M.seam) : x = y := by
  rcases Cover.eq_or_eq_deck_of_proj_eq h with h1 | h1
  · exact NeatPiece.injective_val h1
  · rw [h] at hs
    exact ((deck_mem_piece_iff hs).1 (h1 ▸ NeatPiece.val_mem x) (NeatPiece.val_mem y)).elim

/-- **Lifting paths** whose inner points are off the seams. -/
theorem exists_lift {γ : ℝ → M.carrier} (hγ : Continuous γ) {D : Set ℝ} (hD : IsPreconnected D)
    (hD' : D.Nonempty) (h : ∀ t ∈ D, γ t ∉ M.seam) :
    ∃ l : ℝ → Cover (𝓡∂ 2) M.carrier, Continuous l ∧ (∀ t, Cover.proj (l t) = γ t) ∧
      ∀ t ∈ closure D, l t ∈ M.piece.carrier := by
  obtain ⟨t₀, ht₀⟩ := hD'
  let ξ₀ : Cover (𝓡∂ 2) M.carrier := Cover.mk (γ t₀) (M.disorientation.orient _ (h t₀ ht₀))
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := (Cover.isCoveringMap_proj (I := 𝓡∂ 2)
    (S := M.carrier)).existsUnique_continuousMap_lifts ⟨γ, hγ⟩ t₀ ξ₀ rfl
  have hl' : ∀ t, Cover.proj (l t) = γ t := fun t => congrFun hl t
  refine ⟨l, l.continuous, hl', fun t ht => ?_⟩
  refine closure_minimal (t := l ⁻¹' M.piece.carrier) (fun t ht => ?_)
    (M.piece.isClosed_carrier.preimage l.continuous) ht
  have : PreconnectedSpace D := Subtype.preconnectedSpace hD
  have h1 : IsLocallyConstant fun t : D => l t ∈ M.piece.carrier :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have h2 := Khovanov.DisorientedManifold.eventually_mem_cutSet_iff (ξ₀ := l t)
        (by rw [hl']; exact h t t.2)
      filter_upwards [(l.continuous.comp continuous_subtype_val).continuousAt.eventually h2]
        with s hs
      exact propext hs
  have h2 := h1.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, ht₀⟩
  refine h2.mpr ?_
  change l t₀ ∈ M.piece.carrier
  rw [hl0]
  exact (mem_piece_iff (ξ := ξ₀) (h t₀ ht₀)).2 rfl

/-- A lift to the surface cut open is smooth if its image is. -/
theorem contMDiff_of_proj {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    {l : P → M.piece.Surface} (hl : Continuous fun x => M.piece.val (l x))
    (h : ContMDiff J (𝓡∂ 2) ∞ fun x => Cover.proj (M.piece.val (l x))) : ContMDiff J (𝓠 2) ∞ l :=
  fun x => NeatPiece.contMDiffAt_of_val
    (((Cover.isLocalDiffeomorph_proj _).contMDiffAt_comp_iff_left hl.continuousAt).1 (h x))

/-- **The intervals of the ends lift to the surface cut open.** -/
theorem exists_intervalLift (i : EndInterval S T) :
    ∃ l : Icc (0 : ℝ) 1 → M.piece.Surface, ContMDiff (𝓡∂ 1) (𝓠 2) ∞ l ∧
      ∀ t, Cover.proj (M.piece.val (l t)) = M.interval i t := by
  have h1 : Continuous fun t : ℝ => M.interval i (projIcc (0 : ℝ) 1 zero_le_one t) :=
    (M.contMDiffOn_interval i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => Subtype.prop _
  obtain ⟨l, hl, hp, hK⟩ := exists_lift h1 isPreconnected_Ioo (nonempty_Ioo.2 zero_lt_one)
    fun t ht => by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      exact M.interval_notMem_seam i ht
  rw [closure_Ioo zero_ne_one] at hK
  have h2 : ∀ t : Icc (0 : ℝ) 1, Cover.proj (l t) = M.interval i t := fun t => by
    rw [hp, projIcc_val]
  refine ⟨fun t => ⟨l t, hK t t.2⟩, contMDiff_of_proj (hl.comp continuous_subtype_val) ?_, h2⟩
  exact ((M.contMDiffOn_interval i).comp_contMDiff contMDiff_subtypeVal_Icc Subtype.prop).congr h2

/-- The side of a seam from which a point over the seam is approached. -/
theorem isSide_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot] {l : ι → M.piece.Surface}
    {x : M.piece.Surface} (hl : Tendsto l F (𝓝 x))
    (h0 : ∀ᶠ t in F, Cover.proj (M.piece.val (l t)) ∉ M.seam) {φ : M.carrier → ℝ}
    (hφ : IsDefiningFunction M.disorientation φ (Cover.proj (M.piece.val x))) {b : Bool}
    (hb : ∀ᶠ t in F, 0 < φ (Cover.proj (M.piece.val (l t))) ↔ b = true) :
    M.IsSide (M.piece.val x) b := by
  obtain ⟨b', hb'⟩ := exists_eventually_isSide hφ.mem_seam
  have h1 := hb'.self_of_nhds hφ.mem_seam
  obtain ⟨t, h2, h3, h4⟩ := (h0.and (hb.and (((NeatPiece.contMDiff_val.continuous.tendsto
    x).comp hl).eventually (h1.eventually_pos_iff hφ)))).exists
  rwa [Bool.eq_iff_iff.2 (h3.symm.trans (h4 (NeatPiece.val_mem _) h2))]

section Ends

variable {i : EndInterval S T} {l : Icc (0 : ℝ) 1 → M.piece.Surface} (hl : Continuous l)
  (h : ∀ t, Cover.proj (M.piece.val (l t)) = M.interval i t)

include hl h

/-- The side of a seam from which an interval of an end approaches it. -/
theorem isSide_interval (t₀ : Icc (0 : ℝ) 1) {φ : M.carrier → ℝ}
    (hφ : IsDefiningFunction M.disorientation φ (M.interval i t₀)) {b : Bool}
    (hb : ∀ᶠ t in 𝓝[Ioo 0 1] (t₀ : ℝ), 0 < φ (M.interval i t) ↔ b = true) :
    M.IsSide (M.piece.val (l t₀)) b := by
  have : (𝓝[Ioo 0 1] (t₀ : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact t₀.2
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, Cover.proj (M.piece.val (l (projIcc 0 1 zero_le_one t))) =
      M.interval i t := fun t ht => by rw [h, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  refine isSide_of_tendsto (l := fun t => l (projIcc 0 1 zero_le_one t)) ?_ ?_ ((h t₀).symm ▸ hφ)
    (F := 𝓝[Ioo 0 1] (t₀ : ℝ)) ?_
  · have h2 := ((hl.comp (continuous_projIcc (h := zero_le_one (α := ℝ)))).tendsto
      (t₀ : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
    rwa [comp_apply, projIcc_val] at h2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h1 t ht]
    exact M.interval_notMem_seam i ht
  · filter_upwards [self_mem_nhdsWithin, hb] with t ht ht'
    rwa [h1 t ht]

/-- The side at which an interval of an end starts. -/
theorem isSide_start : M.IsSide (M.piece.val (l 0)) i.start.2 := by
  obtain ⟨φ, hφ⟩ := exists_isDefiningFunction (d := M.disorientation) (x := M.interval i 0)
    (by rw [M.interval_zero]; exact M.mark_mem_seam _)
  have h1 : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {0} := fun t ht => ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩
  exact isSide_interval hl h 0 hφ (nhdsWithin_mono _ h1
    (hφ.eventually_curve (M.contMDiffOn_interval i) (.inl ⟨rfl, M.pointsToSide_start i⟩)))

/-- The side at which an interval of an end finishes. -/
theorem isSide_finish : M.IsSide (M.piece.val (l 1)) i.finish.2 := by
  obtain ⟨φ, hφ⟩ := exists_isDefiningFunction (d := M.disorientation) (x := M.interval i 1)
    (by rw [M.interval_one]; exact M.mark_mem_seam _)
  have h1 : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {1} := fun t ht => ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩
  exact isSide_interval hl h 1 hφ (nhdsWithin_mono _ h1
    (hφ.eventually_curve (M.contMDiffOn_interval i) (.inr ⟨rfl, M.pointsToSide_finish i⟩)))

end Ends

/-- **The circles of the ends lift to the surface cut open.** -/
theorem exists_circleLift (c : S.Circle ⊕ T.Circle) :
    ∃ l : ℝ → M.piece.Surface, ContMDiff 𝓘(ℝ, ℝ) (𝓠 2) ∞ l ∧ Periodic l 1 ∧
      ∀ t, Cover.proj (M.piece.val (l t)) = M.circle c (Circle.exp (2 * Real.pi * t)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => M.circle c (Circle.exp (2 * Real.pi * t)) :=
    (M.contMDiff_circle c).comp
      (isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne').contMDiff
  obtain ⟨l, hl, hp, hK⟩ := exists_lift h1.continuous isPreconnected_univ univ_nonempty
    fun t _ => M.circle_notMem_seam c _
  rw [closure_univ] at hK
  refine ⟨fun t => ⟨l t, hK t trivial⟩, contMDiff_of_proj hl (h1.congr hp), fun t => ?_, hp⟩
  refine eq_of_proj_eq ((hp _).trans ?_) ((hp _).symm ▸ M.circle_notMem_seam c _)
  refine Eq.trans ?_ (hp _).symm
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-! ### The lifts are immersions -/

variable (M) in
/-- The intervals of the ends have no stops. -/
theorem curveVelocity_ne_zero (i : EndInterval S T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (M.interval i) t : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  have key : ∀ {x : M.carrier} {v : EuclideanSpace ℝ (Fin 2)} {b : Bool},
      PointsToSide M.disorientation x v b → v ≠ 0 := by
    rintro x v b ⟨hx, hv⟩ rfl
    obtain ⟨φ, hφ⟩ := exists_isDefiningFunction hx
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x
    rw [hφ.fringe_eq] at hv
    have h1 : 0 < L (if b then 0 else -0) := hv
    simp at h1
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · exact key (M.pointsToSide_start i)
  · exact fun h => key (M.pointsToSide_finish i) (neg_eq_zero.2 h)
  · obtain ⟨-, e, -, he, -⟩ := M.directedAlong_interval i t ht
    exact fun h => e.ne_zero 1 (he.trans h)

/-- The velocity of an interval of an end as a map of the closed interval. -/
theorem mfderiv_interval_one (i : EndInterval S T) (t : Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) (𝓡∂ 2) (fun s : Icc (0 : ℝ) 1 => M.interval i s) t 1 =
      curveVelocity (M.interval i) t := by
  have h1 := ((M.contMDiffOn_interval i).mdifferentiableOn (by simp) t t.2).hasMFDerivWithinAt
  have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t _ :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero t |>.hasMFDerivAt
  have h3 := (h1.comp t (hasMFDerivWithinAt_univ.2 h2) fun s _ => s.2).hasMFDerivAt univ_mem
  exact (DFunLike.congr_fun h3.mfderiv 1).trans (congrArg
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (M.interval i) (Icc 0 1) t) (mfderiv_subtypeVal_Icc_one t))

/-- The lifts of the intervals of the ends are immersions. -/
theorem mfderiv_intervalLift_ne_zero {i : EndInterval S T} {l : Icc (0 : ℝ) 1 → M.piece.Surface}
    (hl : ContMDiff (𝓡∂ 1) (𝓠 2) ∞ l) (h : ∀ t, Cover.proj (M.piece.val (l t)) = M.interval i t)
    (t : Icc (0 : ℝ) 1) : mfderiv (𝓡∂ 1) (𝓠 2) l t ≠ 0 := fun h0 => by
  have h1 : MDifferentiable (𝓠 2) (𝓡∂ 2) fun x => Cover.proj (M.piece.val x) :=
    ((Cover.contMDiff_proj (n := ∞)).comp NeatPiece.contMDiff_val).mdifferentiable (by simp)
  have h2 := mfderiv_comp t (h1 (l t)) (hl.mdifferentiable (by simp) t)
  rw [h0, ContinuousLinearMap.comp_zero] at h2
  refine M.curveVelocity_ne_zero i t.2 ((mfderiv_interval_one i t).symm.trans ?_)
  have h3 : (fun s : Icc (0 : ℝ) 1 => M.interval i s) =
    (fun x => Cover.proj (M.piece.val x)) ∘ l := funext fun s => (h s).symm
  exact (congrArg (fun f : Icc (0 : ℝ) 1 → M.carrier => (mfderiv (𝓡∂ 1) (𝓡∂ 2) f t :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (1 : TangentSpace (𝓡∂ 1) t)) h3).trans
      (DFunLike.congr_fun h2 1)

/-- The lifts of the circles of the ends are immersions. -/
theorem mfderiv_circleLift_ne_zero {c : S.Circle ⊕ T.Circle} {l : ℝ → M.piece.Surface}
    (hl : ContMDiff 𝓘(ℝ, ℝ) (𝓠 2) ∞ l)
    (h : ∀ t, Cover.proj (M.piece.val (l t)) = M.circle c (Circle.exp (2 * Real.pi * t))) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓠 2) l t ≠ 0 := fun h0 => by
  have h1 : MDifferentiable (𝓠 2) (𝓡∂ 2) fun x => Cover.proj (M.piece.val x) :=
    ((Cover.contMDiff_proj (n := ∞)).comp NeatPiece.contMDiff_val).mdifferentiable (by simp)
  have h2 := mfderiv_comp t (h1 (l t)) (hl.mdifferentiable (by simp) t)
  rw [h0, ContinuousLinearMap.comp_zero] at h2
  let g : ℝ → M.carrier := fun s => M.circle c (Circle.exp s)
  have hg : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 2) g :=
    ((M.contMDiff_circle c).comp (isLocalDiffeomorph_circleExp (n := ∞)).contMDiff).mdifferentiable
      (by simp)
  have hm : HasFDerivAt (fun s : ℝ => 2 * Real.pi * s)
    ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t := (hasFDerivAt_id t).const_mul _
  have h3 := ((hg (2 * Real.pi * t)).hasMFDerivAt.comp t hm.hasMFDerivAt).mfderiv
  have h4 : g ∘ (fun s : ℝ => 2 * Real.pi * s) = (fun x => Cover.proj (M.piece.val x)) ∘ l :=
    funext fun s => (h s).symm
  obtain ⟨-, e, -, he, -⟩ := M.directedAlong_circle c (2 * Real.pi * t)
  refine e.ne_zero 1 (he.trans ?_)
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (2 * Real.pi * t)
  have h5 : D ((2 * Real.pi) • 1) = 0 := (DFunLike.congr_fun h3 1).symm.trans
    ((congrArg (fun f : ℝ → M.carrier => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f t :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1) h4).trans (DFunLike.congr_fun h2 1))
  rw [map_smul] at h5
  exact (smul_eq_zero.1 h5).resolve_left Real.two_pi_pos.ne'

end ClarkMorrisonWalker.SmoothCobordism
