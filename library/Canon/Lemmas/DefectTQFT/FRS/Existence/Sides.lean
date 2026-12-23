/-
Segments of decompositions on the boundary and inside.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentSet
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Sides and directions of segments

Where a set is straight it is the boundary near each boundary point, so its segments lie on the
boundary or inside.  A segment on the boundary, pushed to the depth `1`, runs forwards throughout
or backwards throughout.

## Main results

* `DefectTQFT.Net.subset_boundary_of_isPreconnected`: connected straight parts on the boundary.
* `DefectTQFT.FRS.BoundaryCollar.not_forward_ends`: the two ends of a segment on the boundary.
-/

open Set Filter Manifold Metric Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace DefectTQFT

namespace Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]

/-- A connected part of a set on which it is straight lies on the boundary if it meets it. -/
theorem subset_boundary_of_isPreconnected {G P S : Set X}
    (hline : ∀ x ∈ G \ P, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π])
    (hS : IsPreconnected S) (hSG : S ⊆ G \ P) (hmeet : (S ∩ (𝓡∂ 2).boundary X).Nonempty) :
    S ⊆ (𝓡∂ 2).boundary X := by
  intro x hx
  rw [← ModelWithCorners.compl_interior]
  intro hxi
  obtain ⟨y, hy, hyb⟩ := hmeet
  rw [← ModelWithCorners.compl_interior] at hyb
  exact hyb (segment_subset_interior hline hxi (hS.subset_connectedComponentIn hx hSG hy))

end Net

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]

/-- The velocity `w` at `y` runs forwards on the line of depth `1`. -/
def BoundaryCollar.IsForward (c : BoundaryCollar X) (o : Manifold.Orientation (𝓡∂ 2) X) (y : X)
    (w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ v : TangentSpace (𝓡∂ 2) y, (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth y v) < 0 →
    IsPositivePair o y v w

namespace BoundaryCollar

variable (c : BoundaryCollar X) (o : Manifold.Orientation (𝓡∂ 2) X)

/-- Near each time a curve of the boundary, pushed, runs forwards exactly where a continuous
function without zeros is positive, backwards where it is negative. -/
theorem exists_direction {γ : ℝ → X} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) s 1 ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (𝓡∂ 2).boundary X) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ J ∈ 𝓝[Icc 0 1] s₀, ∃ f : ℝ → ℝ, ContinuousOn f J ∧ ∀ s ∈ J, f s ≠ 0 ∧
      ∀ t : ℝ, c.IsForward o (c.push (γ s)) (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ)
        (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) ↔ 0 < t * f s := by
  obtain ⟨φ, hφ, u, δ, hδ, hsrc, hx, hchart⟩ := c.exists_chart (hb s₀ hs₀)
  set e := φ.extend (𝓡∂ 2) with he
  set U : Set Net.Plane := {z | z 0 ∈ Ico (0 : ℝ) 2 ∧ z 1 ∈ Ioo (u - δ) (u + δ)} with hU
  have hUc : Convex ℝ U :=
    ((convex_Ico (0 : ℝ) 2).linear_preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap).inter
      ((convex_Ioo (u - δ) (u + δ)).linear_preimage
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)
  have hO : IsOpen {z : Net.Plane | z 0 ∈ Ioo (0 : ℝ) 2 ∧ z 1 ∈ Ioo (u - δ) (u + δ)} :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))
  have hne : (interior U).Nonempty := ⟨!₂[1, u], (hO.subset_interior_iff (t := U)).2
    (fun z hz => ⟨Ioo_subset_Ico_self hz.1, hz.2⟩) ⟨by norm_num, by simp [hδ]⟩⟩
  have hz : ∀ z : Net.Plane, z = !₂[z 0, z 1] := fun z => by ext i; fin_cases i <;> rfl
  have htgt : MapsTo id U e.target := fun z hzU => by
    rw [id_eq, hz z]
    exact (hchart _ hzU.1 _ hzU.2).1
  have hD : IsDrawingMap (id ∘ e.symm ∘ id) U :=
    isDrawingMap_chart hφ hUc hne contDiff_id (injOn_id _)
      (fun z _ => by rw [fderiv_id]; exact fun a b h => h) htgt contMDiff_id
      Function.injective_id fun z _ => by rw [mfderiv_id]; exact fun a b h => h
  set Φ : Net.Plane → X := id ∘ e.symm ∘ id with hΦ
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign o
  -- the depth through the chart
  have hdepth : ∀ z ∈ U, ∀ a : Net.Plane,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (Φ z) (drawDeriv Φ U z a)) = a 0 := by
    intro z hzU a
    have h1 := (c.contMDiff_depth.mdifferentiableAt (x := Φ z) (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt z (hD.hasMFDerivWithinAt hzU)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, Net.Plane) 𝓘(ℝ, ℝ) (c.depth ∘ Φ) U z
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) := by
      refine ((PiLp.proj 2 (fun _ : Fin 2 => ℝ)
        (0 : Fin 2)).hasFDerivWithinAt.hasMFDerivWithinAt).congr_mono (fun w hw => ?_) ?_
        Subset.rfl <;>
      simp only [Function.comp_apply, hΦ, id_eq]
      · rw [hz w]
        exact (hchart _ hw.1 _ hw.2).2.1
      · rw [hz z]
        exact (hchart _ hzU.1 _ hzU.2).2.1
    have heq := (hD.uniqueDiffOn z hzU).uniqueMDiffWithinAt.eq h1 h2
    exact congrArg (fun L : Net.Plane →L[ℝ] ℝ => L a) heq
  -- the curve in the chart
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] s₀, γ s ∈ φ.source ∧ e (γ s) 1 ∈ Ioo (u - δ) (u + δ) := by
    have hcont : ContinuousWithinAt γ (Icc 0 1) s₀ := hγ.continuousOn s₀ hs₀
    have h1 := hcont.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hsrc)
    refine (eventually_of_mem h1 fun s hs => hs).and ?_
    have h2 : ContinuousWithinAt (fun s => e (γ s) 1) (Icc 0 1) s₀ :=
      (PiLp.continuous_apply 2 _ (1 : Fin 2)).continuousAt.comp_continuousWithinAt
        ((φ.continuousAt_extend hsrc).comp_continuousWithinAt hcont)
    exact h2.preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds (by rw [hx]; simp [hδ]))
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set p := max 0 (s₀ - r / 2) with hp
  set q := min 1 (s₀ + r / 2) with hq
  have hpq : p < q := max_lt (lt_min zero_lt_one (by linarith [hs₀.1]))
    (lt_min (by linarith [hs₀.2]) (by linarith))
  set J := Icc p q with hJdef
  have hJsub : J ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hJ : ∀ s ∈ J, γ s ∈ φ.source ∧ e (γ s) 1 ∈ Ioo (u - δ) (u + δ) := fun s hs => hrJ ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, le_max_right (0 : ℝ) (s₀ - r / 2),
      min_le_right (1 : ℝ) (s₀ + r / 2)], hJsub hs⟩
  set h : ℝ → ℝ := fun s => e (γ s) 1 with hh
  have hhs : ContDiffOn ℝ ∞ h J := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Net.Plane) ∞ (e ∘ γ) J := fun s hs =>
      (φ.contMDiffAt_extend hφ (hJ s hs).1).comp_contMDiffWithinAt s (hγ.mono hJsub s hs)
    exact (contDiffOn_piLp 2).1 (contMDiffOn_iff_contDiffOn.1 h1) 1
  have hpush : ∀ s ∈ J, c.push (γ s) = Φ !₂[1, h s] ∧ !₂[(1 : ℝ), h s] ∈ U := by
    intro s hs
    obtain ⟨hsrc', hu'⟩ := hJ s hs
    have h0 : e (γ s) = !₂[0, h s] := by
      rw [hz (e (γ s)), hh, show e (γ s) 0 = 0 from
        (Net.isBoundaryPoint_iff_zero φ hsrc').1 (hb s (hJsub hs))]
    refine ⟨?_, ⟨by simp, by simpa using hu'⟩⟩
    have := (hchart 0 ⟨le_rfl, two_pos⟩ (h s) hu').2.2.2 zero_le_one
    rw [← h0, e.left_inv (φ.extend_source (I := 𝓡∂ 2) ▸ hsrc'), zero_add] at this
    rw [this]
    rfl
  refine ⟨J, ?_, fun s => -(σ * derivWithin h J s),
    (continuousOn_const.mul (hhs.continuousOn_derivWithin (uniqueDiffOn_Icc hpq) (by simp))).neg,
    fun s hs => ?_⟩
  · refine mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds s₀ (half_pos hr))) ?_
    rintro s ⟨hs, hsr⟩
    rw [mem_ball, Real.dist_eq, abs_lt] at hsr
    exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  obtain ⟨hps, hUs⟩ := hpush s hs
  -- the velocity
  have hd : HasDerivWithinAt (fun s => !₂[(1 : ℝ), h s]) !₂[0, derivWithin h J s] J s := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · refine ((hasDerivWithinAt_const s J (1 : ℝ)).hasFDerivWithinAt.congr_fderiv ?_)
      ext
      simp
    · refine (((hhs.differentiableOn (by simp) s hs).hasDerivWithinAt).hasFDerivWithinAt
        |>.congr_fderiv ?_)
      ext
      simp
  have hu1 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J s := (uniqueDiffOn_Icc hpq s hs).uniqueMDiffWithinAt
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ) (Icc 0 1) s (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = drawDeriv Φ U !₂[1, h s] !₂[0, derivWithin h J s] := by
    have h1 := (hD.hasMFDerivWithinAt hUs).comp s hd.hasFDerivWithinAt.hasMFDerivWithinAt
      (show J ⊆ (fun t => !₂[(1 : ℝ), h t]) ⁻¹' U from fun t ht => (hpush t ht).2)
    have h2 := h1.congr_mono (fun t ht => (hpush t ht).1) hps Subset.rfl
    have h3 := ((c.contMDiff_push.comp_contMDiffOn hγ) s (hJsub hs)).mdifferentiableWithinAt
      (by simp) |>.hasMFDerivWithinAt.mono hJsub
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (hu1.eq h3 h2)).trans ?_
    show drawDeriv Φ U _ (ContinuousLinearMap.toSpanSingleton ℝ _ (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hne0 : derivWithin h J s ≠ 0 := by
    intro h0
    refine hreg s (hJsub hs) (c.injective_mfderiv_push _ ?_)
    rw [map_zero]
    refine Eq.trans ?_ ((hvel.trans ?_) : _ = (0 : EuclideanSpace ℝ (Fin 2)))
    · exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
        (((c.contMDiff_push.mdifferentiableAt (x := γ s) (by simp)).hasMFDerivAt
          |>.comp_hasMFDerivWithinAt s ((hγ s (hJsub hs)).mdifferentiableWithinAt
            (by simp)).hasMFDerivWithinAt).mfderivWithin
          ((uniqueDiffOn_Icc zero_lt_one s (hJsub hs)).uniqueMDiffWithinAt))).symm
    · have : (!₂[0, (0 : ℝ)] : Net.Plane) = 0 := by ext i; fin_cases i <;> rfl
      rw [h0, this, map_zero]
  refine ⟨neg_ne_zero.2 (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hne0), fun t => ?_⟩
  rw [hvel, hps]
  have hsurj : Function.Surjective (drawDeriv Φ U !₂[1, h s]) :=
    (LinearMap.injective_iff_surjective (f := (drawDeriv Φ U !₂[1, h s]).toLinearMap)).1
      (hD.injective_drawDeriv hUs)
  have harea : ∀ a : Net.Plane,
      area a (t • !₂[(0 : ℝ), derivWithin h J s]) = a 0 * (t * derivWithin h J s) := fun a => by
    simp [area]
  constructor
  · intro hf
    have h1 := hdepth _ hUs !₂[-1, 0]
    have h2 := hf (drawDeriv Φ U !₂[1, h s] !₂[-1, 0]) (by rw [h1]; simp)
    erw [← map_smul] at h2
    have h3 := (hsign _ hUs _ _).1 h2
    rw [harea] at h3
    simp at h3
    linarith
  · intro ht v hv
    obtain ⟨a, rfl⟩ := hsurj v
    rw [hdepth _ hUs a] at hv
    erw [← map_smul]
    refine (hsign _ hUs _ _).2 ?_
    rw [harea]
    nlinarith

/-- **The ends of a segment on the boundary.** Its velocities at the two ends do not both run
forwards into it, nor both out of it. -/
theorem not_forward_ends {γ : ℝ → X} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) s 1 ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (𝓡∂ 2).boundary X) {t t' : ℝ} (htt : t * t' < 0)
    (h0 : c.IsForward o (c.push (γ 0)) (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ)
      (Icc 0 1) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))))
    (h1 : c.IsForward o (c.push (γ 1)) (t' • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ γ)
      (Icc 0 1) 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) : False := by
  choose! J hJ f hf hd using fun s hs => c.exists_direction o hγ hreg hb (s₀ := s) hs
  set P : ℝ → Prop := fun s => c.IsForward o (c.push (γ s)) (t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (c.push ∘ γ) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) with hP
  have ht : t ≠ 0 := fun h => by rw [h, zero_mul] at htt; exact lt_irrefl _ htt
  have hloc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] s₀, P s ↔ P s₀ := by
    intro s₀ hs₀
    have hs₀J := mem_of_mem_nhdsWithin hs₀ (hJ s₀ hs₀)
    have hcont : ContinuousWithinAt (fun s => t * f s₀ s) (Icc 0 1) s₀ :=
      ((continuousOn_const.mul (hf s₀ hs₀)) s₀ hs₀J).mono_of_mem_nhdsWithin (hJ s₀ hs₀)
    rcases (mul_ne_zero ht (hd s₀ hs₀ s₀ hs₀J).1).lt_or_gt with hlt | hgt
    · filter_upwards [hJ s₀ hs₀, hcont.eventually_lt_const hlt] with s hs hs'
      exact iff_of_false (fun h => lt_asymm hs' (((hd s₀ hs₀ s hs).2 t).1 h))
        fun h => lt_asymm hlt (((hd s₀ hs₀ s₀ hs₀J).2 t).1 h)
    · filter_upwards [hJ s₀ hs₀, hcont.eventually_const_lt hgt] with s hs hs'
      exact iff_of_true (((hd s₀ hs₀ s hs).2 t).2 hs') (((hd s₀ hs₀ s₀ hs₀J).2 t).2 hgt)
  have hconst : P 0 ↔ P 1 :=
    isPreconnected_Icc.induction₂ (fun a b => P a ↔ P b)
      (fun s hs => (hloc s hs).mono fun s' h => h.symm) (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ h => h.symm) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h1J := mem_of_mem_nhdsWithin (right_mem_Icc.2 zero_le_one) (hJ 1 (right_mem_Icc.2 zero_le_one))
  have hd1 := (hd 1 (right_mem_Icc.2 zero_le_one) 1 h1J).2
  have e1 := (hd1 t).1 (hconst.1 h0)
  have e2 := (hd1 t').1 h1
  nlinarith [mul_pos e1 e2, mul_nonpos_of_nonpos_of_nonneg htt.le (mul_self_nonneg (f 1 1))]

end BoundaryCollar

end FRS

end DefectTQFT

end
