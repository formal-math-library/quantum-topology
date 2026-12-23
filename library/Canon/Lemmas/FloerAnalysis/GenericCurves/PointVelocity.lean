/-
The velocities of the points of a tuple that moves in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.Variation

/-!
# Velocities of points

The fields along a disc in a symmetric product of a surface move the points of its tuples.

## Main definition

* `FloerAnalysis.GenericCurves.pointVelocity`: the velocity of a point in a chart of the surface.

## Main results

* `FloerAnalysis.GenericCurves.contDiffOn_pointVelocity`: the velocities are smooth.
* `FloerAnalysis.GenericCurves.pointVelocity_eq`: the velocities in two charts.
* `FloerAnalysis.GenericCurves.dbar_pointVelocity`: the linearised equation of the disc is the
  Cauchy-Riemann equation for the velocities.
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- A tuple moves in the coordinates `v ↦ Φ (x, v)`. This is the velocity, in the chart `φ`, of its
only point in the disc of radius `r` about `c`. -/
def pointVelocity (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (q : (ℝ × ℝ) × (Fin d → ℂ)) :
    (Fin d → ℂ) →L[ℝ] ℂ :=
  fderiv ℝ (fun v => coordinate φ c r (Φ (q.1, v))) q.2

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ φ' : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {r r' : ℝ}

/-- The coordinate of the point is a smooth function. -/
theorem contDiffAt_coordinate (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) (hqs : Φ q ∈ onePoint φ c r d) :
    ContDiffAt ℝ ∞ (fun q => coordinate φ c r (Φ q)) q := by
  have h1 := (contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hqs)
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (coordinate φ c r) (Φ q) :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  exact (h2.comp q (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq))).contDiffAt

/-- The velocities are smooth. -/
theorem contDiffOn_pointVelocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) :
    ContDiffOn ℝ ∞ (pointVelocity Φ φ c r) (V ∩ Φ ⁻¹' onePoint φ c r d) := by
  refine fun q hq => ContDiffAt.contDiffWithinAt (ContDiffAt.fderiv (n := ∞)
    (f := fun (q : (ℝ × ℝ) × (Fin d → ℂ)) v => coordinate φ c r (Φ (q.1, v))) ?_ contDiffAt_snd
      le_rfl)
  exact (contDiffAt_coordinate h hφ hc hq.1 hq.2).comp (q, q.2)
    (f := fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) => (a.1.1, a.2)) (by fun_prop)

/-- The velocities are derivatives in the second variable. -/
private theorem pointVelocity_apply (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) (hqs : Φ q ∈ onePoint φ c r d) (v : Fin d → ℂ) :
    pointVelocity Φ φ c r q v = fderiv ℝ (fun q => coordinate φ c r (Φ q)) q (0, v) := by
  have h1 : HasFDerivAt (fun q => coordinate φ c r (Φ q)) _ (q.1, q.2) :=
    ((contDiffAt_coordinate h hφ hc hq hqs).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (h1.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv v

/-- The velocities in two charts. -/
theorem pointVelocity_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc' : closedBall c' r' ⊆ φ'.target)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) {s : S} {t : Multiset S}
    (hs : points (Φ q) = s ::ₘ t) (hsφ : s ∈ φ.source ∧ ‖φ s - c‖ < r)
    (hsφ' : s ∈ φ'.source ∧ ‖φ' s - c'‖ < r')
    (ht : ∀ p ∈ t, (p ∈ φ.source → r < ‖φ p - c‖) ∧ (p ∈ φ'.source → r' < ‖φ' p - c'‖))
    (v : Fin d → ℂ) :
    pointVelocity Φ φ' c' r' q v = deriv (φ' ∘ φ.symm) (φ s) * pointVelocity Φ φ c r q v := by
  have h1 : Φ q ∈ onePoint φ c r d := ⟨s, t, hs, hsφ.1, hsφ.2, fun p hp => (ht p hp).1⟩
  have h2 : Φ q ∈ onePoint φ' c' r' d := ⟨s, t, hs, hsφ'.1, hsφ'.2, fun p hp => (ht p hp).2⟩
  have h3 : c + coordinate φ c r (Φ q) = φ s := by
    rw [coordinate_eq hs hsφ.1 hsφ.2 fun p hp => (ht p hp).1, add_sub_cancel]
  have h4 := contMDiffOn_coordinate (d := d) hφ hc
  have h5 : ∀ᶠ s' in 𝓝 (Φ q), coordinate φ' c' r' s' =
      (φ' ∘ φ.symm) (c + coordinate φ c r s') - c' := by
    have h6 : ContinuousAt (fun s' : SymmetricProductSpace S d => φ.symm (c + coordinate φ c r s'))
        (Φ q) :=
      ContinuousAt.comp (by rw [h3]; exact φ.continuousAt_symm (φ.map_source hsφ.1))
        (continuousAt_const.add (h4.continuousOn.continuousAt ((isOpen_onePoint hc).mem_nhds h1)))
    have h7 : IsOpen {p | p ∈ φ'.source ∧ ‖φ' p - c'‖ < r'} :=
      (φ'.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage φ'.open_source isOpen_Iio
    filter_upwards [(isOpen_onePoint hc).mem_nhds h1, (isOpen_onePoint hc').mem_nhds h2,
      h6.eventually (h7.mem_nhds (by
        beta_reduce
        rw [h3, φ.left_inv hsφ.1]
        exact hsφ'))] with s' ⟨p, t, hpt, hp, hp', ht⟩ ⟨p₁, t₁, hpt₁, hp₁, hp₁', ht₁⟩ h8
    rw [coordinate_eq hpt hp hp' ht, add_sub_cancel, φ.left_inv hp] at h8
    have h9 : p ∈ p₁ ::ₘ t₁ := by
      rw [← hpt₁, hpt]
      exact Multiset.mem_cons_self _ _
    obtain rfl | h9 := Multiset.mem_cons.1 h9
    · rw [coordinate_eq hpt hp hp' ht, coordinate_eq hpt₁ hp₁ hp₁' ht₁, add_sub_cancel,
        Function.comp_apply, φ.left_inv hp]
    · exact absurd h8.2 (ht₁ p h9 h8.1).not_gt
  have h6 : DifferentiableAt ℂ (φ' ∘ φ.symm) (φ s) := by
    refine (ContMDiffAt.comp (I' := 𝓘(ℂ)) (φ s) ((contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_source.mem_nhds ?_)) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hsφ.1)))).contDiffAt.differentiableAt (by simp)
    rw [φ.left_inv hsφ.1]
    exact hsφ'.1
  have h7 : ContinuousAt (fun v => Φ (q.1, v)) q.2 :=
    ((h.contMDiffOn.continuousOn.continuousAt (h.isOpen_source.mem_nhds hq)).comp
      (f := fun v => (q.1, v)) (by fun_prop) :)
  have h8 : DifferentiableAt ℝ (fun v => coordinate φ c r (Φ (q.1, v))) q.2 :=
    ((contDiffAt_coordinate h hφ hc hq h1).differentiableAt (by simp)).comp q.2
      (f := fun v => (q.1, v)) (by fun_prop)
  rw [← h3] at h6 ⊢
  have h9 := ((h6.hasFDerivAt.restrictScalars ℝ).comp q.2 (h8.hasFDerivAt.const_add c)).sub_const c'
  rw [pointVelocity, (h9.congr_of_eventuallyEq (h7.eventually h5)).fderiv, pointVelocity]
  simp [mul_comm]

/-- **The linearised equation** of the disc is the Cauchy-Riemann equation for the velocities. -/
theorem dbar_pointVelocity (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) (hqs : stripForm u q ∈ onePoint φ c r d) {η : ℝ × ℝ → Fin d → ℂ}
    (hη : DifferentiableAt ℝ η q) :
    let M (a : ℝ × ℝ) : ℂ := pointVelocity Φ φ c r (a, CR.rep ξ a) (η a)
    fderiv ℝ M q (1, 0) + I * fderiv ℝ M q (0, 1) = pointVelocity Φ φ c r (q, CR.rep ξ q)
      (linearExpr Φ (complexStructurePath _) (CR.rep ξ) η q) := by
  intro M
  have hnh : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq) fun b hb =>
    ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hV (a : ℝ × ℝ) (ha : a ∈ strip) : (a, CR.rep ξ a) ∈ V := h.subset_source ⟨ha, hξ.mem_ball a⟩
  have hJ := isAlmostComplexPath_complexStructurePath (d := d) (X := SymmetricProductSpace S d)
  obtain ⟨-, hsm, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hhol fun q hq => (hξ.eq_inverse h hq).1
  have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm u a) :=
    eventually_of_mem hnh fun a ha => (hξ.eq_inverse h ha).2.symm
  have hξd : DifferentiableAt ℝ (CR.rep ξ) q :=
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).congr_of_eventuallyEq hev).differentiableAt
      (by simp)
  have hO : V ∩ Φ ⁻¹' onePoint φ c r d ∈ 𝓝 (q, CR.rep ξ q) :=
    (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source (isOpen_onePoint hc)).mem_nhds
      ⟨hV q (mem_of_mem_nhds hnh), by rwa [mem_preimage, ← hξ.2 q (mem_of_mem_nhds hnh)]⟩
  have hM : M =ᶠ[𝓝 q] fun a =>
      fderiv ℝ (fun q => coordinate φ c r (Φ q)) (a, CR.rep ξ a) (0, η a) := by
    filter_upwards [(continuousAt_id.prodMk hξd.continuousAt).eventually hO] with a ha
    exact pointVelocity_apply h hφ hc ha.1 ha.2 (η a)
  have hAB := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hV' : V ∩ {a : (ℝ × ℝ) × (Fin d → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, CR.rep ξ q) :=
    inter_mem (mem_of_superset hO inter_subset_left)
      ((continuous_fst.comp continuous_fst).continuousAt (Icc_mem_nhds hq.1.1 hq.1.2))
  have hin : ContinuousAt (fun v : Fin d → ℂ => (q, v)) (CR.rep ξ q) := by fun_prop
  obtain ⟨i⟩ : Nonempty (Fin d) := by
    obtain ⟨p, t, hpt, -⟩ := hqs
    have := card_points (stripForm u q)
    rw [hpt, Multiset.card_cons] at this
    exact ⟨⟨0, by omega⟩⟩
  have hid : ∀ᶠ v in 𝓝 (CR.rep ξ q), _ ∧ _ := (hin.eventually hO).mono fun v hv => by
    have h1 := fibreDeriv_chartA_smulI (Φ := Φ) (q := (q, v)) (e := fun s _ => coordinate φ c r s)
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv.1)).mdifferentiableAt (by simp))
      ((contMDiffAt_pi_space.2 fun _ => (contMDiffOn_coordinate hφ hc).contMDiffAt
        ((isOpen_onePoint hc).mem_nhds hv.2)).mdifferentiableAt (by simp)) (h.isInvertible _ hv.1)
    have h2 : fderiv ℝ ((fun s (_ : Fin d) => coordinate φ c r s) ∘ Φ) (q, v) =
        .pi fun _ => fderiv ℝ (fun q => coordinate φ c r (Φ q)) (q, v) :=
      fderiv_pi fun _ => (contDiffAt_coordinate h hφ hc hv.1 hv.2).differentiableAt (by simp)
    rw [h2] at h1
    exact And.intro (fun w => congrFun (h1.1 w) i) (congrFun h1.2 i)
  have key := dbar_fderiv_comp (L := (I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
    (((contDiffAt_coordinate h hφ hc (mem_of_mem_nhds hO).1 (mem_of_mem_nhds hO).2)).of_le
      ENat.LEInfty.out) (hid.mono fun v hv => hv.1) (hid.mono fun v hv => hv.2)
    (((hAB.1.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop))
    (((hAB.2.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop)) hξd hη (by
      rw [hev.fderiv_eq, hev.eq_of_nhds]
      exact heq q hq.1)
  rw [hM.fderiv_eq, pointVelocity_apply h hφ hc (mem_of_mem_nhds hO).1 (mem_of_mem_nhds hO).2]
  exact key

end FloerAnalysis.GenericCurves
