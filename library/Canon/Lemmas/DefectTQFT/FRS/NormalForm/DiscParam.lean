/-
Discs of a surface given by parametrisations.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc

/-!
# Discs from parametrisations

A smooth injective map of an open round disc of the half plane, off the boundary line, with
bijective differentials parametrises the smaller concentric discs of a surface.

## Main results

* `DefectTQFT.Net.exists_disc_of_parametrisation`: the discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- **A parametrised disc.**  A smooth injective map with bijective differentials of an open disc
off the boundary line is the inverse coordinate map of the smaller concentric discs. -/
theorem exists_disc_of_parametrisation {P : Plane → X} {c : Plane} {R R' : ℝ} (hR : 0 < R)
    (hR' : R < R') (hc : R' ≤ c 0) (hP : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ P (ball c R'))
    (hinj : InjOn P (ball c R'))
    (hbij : ∀ z ∈ ball c R', Bijective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) P z)) :
    ∃ U : Disc X, U.centre = c ∧ U.radius = R ∧ U.chart.source = P '' ball c R' ∧
      U.carrier = P '' closedBall c R ∧ U.carrier ⊆ (𝓡∂ 2).interior X ∧
      ∀ z ∈ ball c R', U.coord (P z) = z := by
  have hup : ∀ z ∈ ball c R', z ∈ range (𝓡∂ 2) := fun z hz => by
    have h := PiLp.dist_apply_le (p := 2) z c 0
    rw [Real.dist_eq] at h
    rw [range_model]
    show 0 ≤ z 0
    linarith [(abs_le.1 h).1, mem_ball.1 hz]
  have hi : ball c R' ⊆ (𝓘(ℝ, Plane)).interior Plane := fun z _ =>
    BoundarylessManifold.isInteriorPoint
  obtain ⟨hopen, hint⟩ :=
    Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv isOpen_ball hi hP hbij
  set Q : X → Plane := invFunOn P (ball c R') with hQ
  have hQP : ∀ z ∈ ball c R', Q (P z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hQm : ∀ x ∈ P '' ball c R', Q x ∈ ball c R' ∧ P (Q x) = x := fun x ⟨z, hz, e⟩ =>
    ⟨invFunOn_mem ⟨z, hz, e⟩, invFunOn_eq ⟨z, hz, e⟩⟩
  have hQs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ Q (P '' ball c R') := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Clasper.SupportedIsotopy.contMDiffAt_invFunOn isOpen_ball hi hP hinj hbij
      hz).contMDiffWithinAt
  let φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2) :=
    { toFun := fun x => (𝓡∂ 2).symm (Q x)
      invFun := fun w => P ((𝓡∂ 2) w)
      source := P '' ball c R'
      target := (𝓡∂ 2) ⁻¹' ball c R'
      map_source' := fun x hx => by
        show (𝓡∂ 2) ((𝓡∂ 2).symm (Q x)) ∈ ball c R'
        rw [(𝓡∂ 2).right_inv (hup _ (hQm x hx).1)]
        exact (hQm x hx).1
      map_target' := fun w hw => mem_image_of_mem P hw
      left_inv' := fun x hx => by
        show P ((𝓡∂ 2) ((𝓡∂ 2).symm (Q x))) = x
        rw [(𝓡∂ 2).right_inv (hup _ (hQm x hx).1), (hQm x hx).2]
      right_inv' := fun w hw => by
        show (𝓡∂ 2).symm (Q (P ((𝓡∂ 2) w))) = w
        rw [hQP _ hw, (𝓡∂ 2).left_inv]
      open_source := hopen
      open_target := isOpen_ball.preimage (𝓡∂ 2).continuous
      continuousOn_toFun := (𝓡∂ 2).continuous_symm.comp_continuousOn hQs.continuousOn
      continuousOn_invFun := hP.continuousOn.comp (𝓡∂ 2).continuous.continuousOn fun w hw => hw }
  have hext : ∀ x ∈ φ.source, φ.extend (𝓡∂ 2) x = Q x := fun x hx =>
    (𝓡∂ 2).right_inv (hup _ (hQm x hx).1)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (𝓡∂ 2).contMDiffOn_symm.comp hQs fun x hx => hup _ (hQm x hx).1
    · exact hP.comp (𝓡∂ 2).contMDiff.contMDiffOn fun w hw => hw
  have htgt : closedBall c R ∩ upper ⊆ (φ.extend (𝓡∂ 2)).target := fun z hz => by
    have hz' := closedBall_subset_ball hR' hz.1
    rw [φ.extend_target]
    refine ⟨?_, hup z hz'⟩
    show (𝓡∂ 2) ((𝓡∂ 2).symm z) ∈ ball c R'
    rwa [(𝓡∂ 2).right_inv (hup z hz')]
  let U : Disc X :=
    { chart := φ
      chart_mem := hφ
      centre := c
      centre_mem := by linarith
      radius := R
      radius_pos := hR
      subset_target := htgt
      centred := Or.inr (hR'.trans_le hc) }
  have hco : ∀ z ∈ ball c R', U.coord (P z) = z := fun z hz =>
    (hext _ (mem_image_of_mem P hz)).trans (hQP z hz)
  have hcar : U.carrier = P '' closedBall c R := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxR⟩
      refine ⟨Q x, ?_, (hQm x hx).2⟩
      rwa [mem_preimage, Disc.coord, hext x hx] at hxR
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := closedBall_subset_ball hR' hz
      exact ⟨mem_image_of_mem P hz', by rwa [mem_preimage, hco z hz']⟩
  exact ⟨U, rfl, rfl, rfl, hcar,
    hcar.trans_subset ((image_mono (closedBall_subset_ball hR')).trans hint), hco⟩

end DefectTQFT.Net

end
