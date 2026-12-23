/-
Fields along a disc of a symmetric product that move one point of its tuples.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CrossingStrand
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity

/-!
# Moving one point

Where a disc of a symmetric product of a surface has one point in a coordinate disc of the surface,
this point can be moved, and the others stay where they are.

## Main definition

* `FloerAnalysis.GenericCurves.pointMotion`: the motion of one point.

## Main results

* `FloerAnalysis.GenericCurves.pointVelocity_comp_strandField`: the velocities of the points.
* `FloerAnalysis.GenericCurves.contDiffOn_strip_pointMotion`: the motion is smooth.
* `FloerAnalysis.GenericCurves.pointVelocity_pointMotion`: only one of them moves.
-/

open Filter FloerAnalysis.TR HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ}
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ φ' : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {r r' : ℝ}

/-- The field along the disc `u`, in the chart family `Ψ`, that moves the only point of a tuple in
the disc of radius `r` about `c`, and leaves the others where they are. -/
def pointMotion (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (φ : OpenPartialHomeomorph S ℂ) (c : ℂ)
    (r : ℝ) : ℝ × ℝ → ℂ →L[ℝ] (Fin d → ℂ) :=
  strandField Ψ fun q z => moveIn φ c r z (stripForm u q)

/-- Moving the only point of a tuple in a disc is smooth in the motion. -/
theorem contMDiffAt_moveIn_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d} (hs : s ∈ onePoint φ c r d) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun z => moveIn φ c r z s) 0 :=
  ContMDiffAt.comp (g := fun a : SymmetricProductSpace S d × ℂ => moveIn φ c r a.2 a.1) (0 : ℂ)
    (contMDiffAt_moveIn (d := d) hφ hc hs) (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The motion of one point is the derivative of the moved tuple. -/
theorem hasFDerivAt_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqs : stripForm u q ∈ onePoint φ c r d) :
    HasFDerivAt (fun z => Ψ (q, moveIn φ c r z (stripForm u q))) (pointMotion Ψ u φ c r q) 0 := by
  have hW0 : (q, moveIn φ c r 0 (stripForm u q)) ∈ W := by
    rw [moveIn_zero]
    exact (hξ.eq_inverse h hq).1
  exact ((ContMDiffAt.comp (g := Ψ) (0 : ℂ) (h.contMDiffOn_inverse.contMDiffAt
    (h.isOpen_target.mem_nhds hW0)) (contMDiffAt_const.prodMk (contMDiffAt_moveIn_zero hφ hc hqs)
      )).contDiffAt.differentiableAt (by simp)).hasFDerivAt

/-- When the point in one disc is moved, the velocity of the point in another disc is the
derivative of its coordinate. -/
theorem pointVelocity_comp_strandField (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc' : closedBall c' r' ⊆ φ'.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqs : stripForm u q ∈ onePoint φ c r d) (hqs' : stripForm u q ∈ onePoint φ' c' r' d)
    {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => coordinate φ' c' r' (moveIn φ c r z (stripForm u q))) L 0) :
    (pointVelocity Φ φ' c' r' (q, CR.rep ξ q)).comp
      (strandField Ψ (fun q z => moveIn φ c r z (stripForm u q)) q) = L := by
  obtain ⟨hW, hΨ⟩ := hξ.eq_inverse h hq
  have h8 := onePoint_props (d := d) hφ' hc'
  -- the coordinate in the chart family
  have h1 : DifferentiableAt ℝ (fun v => coordinate φ' c' r' (Φ (q, v))) (CR.rep ξ q) := by
    have h2 := h8.2.1.contMDiffAt (h8.1.mem_nhds hqs')
    have h3 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (coordinate φ' c' r') (stripForm u q) :=
      ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩
    have h4 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun v => Φ (q, v)) (CR.rep ξ q) :=
      ContMDiffAt.comp (g := Φ) _ (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds
        (h.subset_source ⟨hq, hξ.mem_ball q⟩))) (contDiff_prodMk_right q).contDiffAt.contMDiffAt
    exact (ContMDiffAt.comp_of_eq h3 h4 (hξ.2 q hq).symm).contDiffAt.differentiableAt (by simp)
  -- the velocity of the motion
  have hW0 : (q, moveIn φ c r 0 (stripForm u q)) ∈ W := by rwa [moveIn_zero]
  have h3 := HasFDerivAt.comp (g := fun v => coordinate φ' c' r' (Φ (q, v)))
    (g' := pointVelocity Φ φ' c' r' (q, CR.rep ξ q)) (0 : ℂ)
    (by rw [moveIn_zero, hΨ]; exact h1.hasFDerivAt) (hasFDerivAt_pointMotion h hξ hφ hc hq hqs)
  refine h3.unique (hL.congr_of_eventuallyEq ?_)
  filter_upwards [(continuousAt_const.prodMk (contMDiffAt_moveIn_zero hφ hc hqs).continuousAt
    ).eventually (h.isOpen_target.mem_nhds hW0)] with z hz
  simp only [Function.comp_apply, (h.right_inv _ hz).2]

/-- The motion of one point is smooth up to the edges. -/
theorem contDiffOn_strip_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    ContDiffOn ℝ ∞ (pointMotion Ψ u φ c r) {q ∈ strip | stripForm u q ∈ onePoint φ c r d} := by
  intro q hq
  have hW0 : (q, moveIn φ c r 0 (stripForm u q)) ∈ W := by
    rw [moveIn_zero]
    exact (hξ.eq_inverse h hq.1).1
  have h1 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × ℂ => stripForm u a.1) (strip ×ˢ univ) (q, 0) :=
    ContMDiffWithinAt.comp (g := stripForm u) (q, (0 : ℂ))
      (contMDiffOn_stripForm_of_smooth hsm q hq.1)
      contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt fun a ha => ha.1
  have h2 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × ℂ => moveIn φ c r a.2 (stripForm u a.1)) (strip ×ˢ univ) (q, 0) :=
    (contMDiffAt_moveIn hφ hc hq.2).comp_contMDiffWithinAt (q, (0 : ℂ))
      (h1.prodMk contDiff_snd.contDiffAt.contMDiffAt.contMDiffWithinAt)
  have h3 : ContDiffWithinAt ℝ ∞
      (fun a : (ℝ × ℝ) × ℂ => Ψ (a.1, moveIn φ c r a.2 (stripForm u a.1))) (strip ×ˢ univ) (q, 0) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hW0)).comp_contMDiffWithinAt
      (q, (0 : ℂ)) (contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt.prodMk h2)
      ).contDiffWithinAt
  have h4 := ContDiffWithinAt.fderivWithin
    (f := fun q z => Ψ (q, moveIn φ c r z (stripForm u q))) (g := fun _ => (0 : ℂ)) (m := ∞) h3
    contDiffWithinAt_const uniqueDiffOn_univ le_rfl hq.1 (fun _ _ => mem_univ _)
  simp only [fderivWithin_univ] at h4
  exact h4.mono (sep_subset _ _)

/-- The motion of one point is smooth. -/
theorem contDiffOn_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    ContDiffOn ℝ ∞ (pointMotion Ψ u φ c r) {q ∈ openStrip | stripForm u q ∈ onePoint φ c r d} :=
  (contDiffOn_strip_pointMotion h hsm hξ hφ hc).mono fun _ hq =>
    ⟨⟨Ioo_subset_Icc_self hq.1.1, mem_univ _⟩, hq.2⟩

/-- **One point can be moved** with any velocity, and the others stay where they are. -/
theorem pointVelocity_pointMotion (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ} (hq : q ∈ strip) {s : S} {t : Multiset S}
    (hst : points (stripForm u q) = s ::ₘ t) (hs : s ∈ φ.source) (hsr : ‖φ s - c‖ < r)
    (ht : ∀ p ∈ t, p ∈ φ.source → r < ‖φ p - c‖) (b : ℂ) :
    pointVelocity Φ φ c r (q, CR.rep ξ q) (pointMotion Ψ u φ c r q b) = b ∧
      ∀ φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r' : ℝ), closedBall c' r' ⊆ φ'.target →
        stripForm u q ∈ onePoint φ' c' r' d → (s ∈ φ'.source → r' < ‖φ' s - c'‖) →
        pointVelocity Φ φ' c' r' (q, CR.rep ξ q) (pointMotion Ψ u φ c r q b) = 0 := by
  classical
  have hqs : stripForm u q ∈ onePoint φ c r d := ⟨s, t, hst, hs, hsr, ht⟩
  constructor
  · have h1 := pointVelocity_comp_strandField h hξ hφ hc hφ hc hq hqs hqs
      (L := .id ℝ ℂ) (((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add
        (coordinate φ c r (stripForm u q))).congr_of_eventuallyEq ?_)
    · exact DFunLike.congr_fun h1 b
    · have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖coordinate φ c r (stripForm u q) + z‖ < r :=
        Continuous.tendsto (by fun_prop) 0 |>.eventually_lt_const (by
          rwa [add_zero, coordinate_eq hst hs hsr ht])
      filter_upwards [h2] with z hz using ((onePoint_props hφ hc).2.2 _ hqs z hz).2.1
  · intro φ' hφ' c' r' hc' hqs' hs'
    have h1 := pointVelocity_comp_strandField h hξ hφ hc hφ' hc' hq hqs hqs' (L := 0)
      ((hasFDerivAt_const (coordinate φ' c' r' (stripForm u q)) (0 : ℂ)).congr_of_eventuallyEq ?_)
    · exact DFunLike.congr_fun h1 b
    · have hK : IsClosed (φ'.symm '' closedBall c' r') :=
        ((isCompact_closedBall c' r').image_of_continuousOn
          (φ'.continuousOn_symm.mono hc')).isClosed
      have hout : ∀ p ∉ φ'.symm '' closedBall c' r', ¬(p ∈ φ'.source ∧ ‖φ' p - c'‖ < r') :=
        fun p hp hp' => hp ⟨φ' p, mem_closedBall_iff_norm.2 hp'.2.le, φ'.left_inv hp'.1⟩
      have hsK : s ∉ φ'.symm '' closedBall c' r' := by
        rintro ⟨w, hw, rfl⟩
        have h2 := hs' (φ'.map_target (hc' hw))
        rw [φ'.right_inv (hc' hw)] at h2
        exact h2.not_ge (mem_closedBall_iff_norm.1 hw)
      have h2 : ContinuousAt (fun z => φ.symm (φ s + z)) 0 :=
        ContinuousAt.comp_of_eq (φ.continuousAt_symm (φ.map_source hs)) (by fun_prop)
          (add_zero _)
      filter_upwards [h2.eventually (hK.isOpen_compl.mem_nhds (by
        simpa only [add_zero, φ.left_inv hs, mem_compl_iff] using hsK))] with z hz
      rw [coordinate, coordinate, points_moveIn hst hs hsr ht, hst, Multiset.map_cons,
        Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, if_neg (hout _ hz),
        if_neg (hout _ hsK)]

/-- Fields along the disc that give one point any velocity, and leave the others where they are. -/
theorem exists_pointVelocity_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    ∃ T : ℝ × ℝ → ℂ →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ T {q ∈ openStrip | stripForm u q ∈ onePoint φ c r d} ∧
      ∀ q ∈ openStrip, ∀ (s : S) (t : Multiset S), points (stripForm u q) = s ::ₘ t →
        s ∈ φ.source → ‖φ s - c‖ < r → (∀ p ∈ t, p ∈ φ.source → r < ‖φ p - c‖) → ∀ b : ℂ,
        pointVelocity Φ φ c r (q, CR.rep ξ q) (T q b) = b ∧
        ∀ φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r' : ℝ), closedBall c' r' ⊆ φ'.target →
          stripForm u q ∈ onePoint φ' c' r' d → (s ∈ φ'.source → r' < ‖φ' s - c'‖) →
          pointVelocity Φ φ' c' r' (q, CR.rep ξ q) (T q b) = 0 :=
  ⟨pointMotion Ψ u φ c r, contDiffOn_pointMotion h hsm hξ hφ hc, fun _ hq _ _ hst hs hsr ht b =>
    pointVelocity_pointMotion h hξ hφ hc ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩ hst hs hsr ht b⟩

open Classical in
/-- The velocities of a motion of one point, in all discs. -/
theorem pointVelocity_pointMotion_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc' : closedBall c' r' ⊆ φ'.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqs : stripForm u q ∈ onePoint φ c r d) (hqs' : stripForm u q ∈ onePoint φ' c' r' d) (b : ℂ) :
    let s := φ.symm (c + coordinate φ c r (stripForm u q))
    let s' := φ'.symm (c' + coordinate φ' c' r' (stripForm u q))
    pointVelocity Φ φ' c' r' (q, CR.rep ξ q) (pointMotion Ψ u φ c r q b) =
      if s = s' then deriv (φ' ∘ φ.symm) (φ s) * b else 0 := by
  intro s s'
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hqs (p := s) rfl
  obtain ⟨t', h5, h6, h7, h8⟩ := exists_points_eq_cons_coordinate hqs' (p := s') rfl
  clear_value s s'
  have h9 := pointVelocity_pointMotion h hξ hφ hc hq h1 h2 h3 h4 b
  split_ifs with hs
  · rw [← hs] at h5 h6 h7
    obtain rfl := (Multiset.cons_inj_right _).1 (h1.symm.trans h5)
    rw [pointVelocity_eq h hφ hc hφ' hc' (q := (q, CR.rep ξ q)) (h.subset_source
      ⟨hq, hξ.mem_ball q⟩) ((congrArg points (hξ.2 q hq)).symm.trans h1) ⟨h2, h3⟩ ⟨h6, h7⟩
      fun p hp => ⟨h4 p hp, h8 p hp⟩, h9.1]
  · refine h9.2 φ' hφ' c' r' hc' hqs' (h8 _ ?_)
    exact (Multiset.mem_cons.1 (h5 ▸ h1 ▸ Multiset.mem_cons_self _ _)).resolve_left hs

end FloerAnalysis.GenericCurves
