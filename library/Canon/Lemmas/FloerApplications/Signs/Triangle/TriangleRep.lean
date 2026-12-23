/-
The representative of a section in a chart family along a triangle.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.LocalLinearisation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe

/-!
# Representatives from charts along triangles

A section of a chart family along a triangle gives a representative: the map of the section, the
fibre derivatives there as frame and the term of order zero of the linearised equation as
potential.  The structures of the family read in this frame are the leading coefficient.  It is
smooth off the origin, carries the real vectors to the tangents of the tori on the edges, and where
the section solves the equation its operator is the linearised equation.

## Main definitions

* `FarFloer.Signs.triangleRep`: the representative.

## Main results

* `FarFloer.Signs.frameStructure_triangleRep`: the leading coefficient.
* `FarFloer.Signs.contMDiffOn_triangleRep`, `FarFloer.Signs.contDiffOn_potential_triangleRep`:
  smoothness.
* `FarFloer.Signs.frame_image_triangleRep`: the edges.
* `FarFloer.Signs.isTriangleLinearization_triangleRep`: the linearisation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator triangleSections
  IsTriangleLinearization)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative of the section `f` of the chart family `Φ` along a triangle, for the family
of structures `K`: that of the family of paths `t ↦ (s ↦ K (trianglePoint (s, t)))`. -/
abbrev triangleRep (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (f : ℝ × ℝ → Fin d → ℂ) : StripRep d X :=
  Continuation.memberRep Φ (fun t s => K (trianglePoint (s, t))) f

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {f : ℝ × ℝ → Fin d → ℂ}

/-- The map of the representative. -/
theorem map_triangleRep (q : ℝ × ℝ) : (triangleRep Φ K f).map q = Φ (q, f q) := rfl

/-- The frame of the representative. -/
theorem frame_triangleRep (q : ℝ × ℝ) :
    (triangleRep Φ K f).frame q = GLUB.fibreDeriv Φ (q, f q) := rfl

/-- The potential is that of the structure at the point. -/
theorem potential_triangleRep (q : ℝ × ℝ) : (triangleRep Φ K f).potential q =
    Transverse.chartPotential Φ (fun _ => K (stripPoint q)) f q := by
  rw [Orientation.stripPoint_eq_stripMap]
  rfl

/-- The map is the one of the representatives of the single structures. -/
theorem map_triangleRep_eq (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (triangleRep Φ K f).map = (Transverse.chartRep Φ J f).map :=
  funext fun q => (map_triangleRep q).trans (Transverse.map_chartRep Φ J f q).symm

/-- The frame is the one of the representatives of the single structures. -/
theorem frame_triangleRep_eq (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (triangleRep Φ K f).frame = (Transverse.chartRep Φ J f).frame :=
  funext fun q => (frame_triangleRep q).trans (Transverse.frame_chartRep Φ J f q).symm

/-- The family read in the frame is the leading coefficient. -/
theorem frameStructure_triangleRep (q : ℝ × ℝ) :
    frameStructure (triangleRep Φ K f) K q =
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, f q) := by
  rw [triangleLead, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
  rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The derivative in the fibre, along a section, of a function smooth on a set times a ball. -/
theorem contDiffOn_fderiv_along {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ρ : ℝ}
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S)
    (hsmall : ∀ p ∈ S, ‖f p‖ < ρ) {F : (ℝ × ℝ) × (Fin d → ℂ) → Z}
    (hF : ContDiffOn ℝ ∞ F (S ×ˢ ball 0 ρ)) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun w => F (p, w)) (f p)) S := by
  have hu : UniqueDiffOn ℝ (S ×ˢ ball (0 : Fin d → ℂ) ρ) := hS.prod isOpen_ball.uniqueDiffOn
  refine (((hF.fderivWithin hu le_rfl).clm_comp (contDiffOn_const
    (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).comp (contDiffOn_id.prodMk hf)
    fun p hp => ⟨hp, mem_ball_zero_iff.2 (hsmall p hp)⟩).congr fun p hp => ?_
  exact ((((hF.differentiableOn (by simp) (p, f p)
    ⟨hp, mem_ball_zero_iff.2 (hsmall p hp)⟩).hasFDerivWithinAt.comp (f p)
    (hasFDerivAt_prodMk_right p (f p)).hasFDerivWithinAt
    fun w hw => (⟨hp, hw⟩ : (p, w) ∈ S ×ˢ ball (0 : Fin d → ℂ) ρ))).hasFDerivAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hsmall p hp)))).fderiv

variable {Tα Tβ Tγ : Set X} {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip)
  (hsmall : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ < ρ)
include hc hsmall

/-- The values of the section lie in the domain. -/
theorem mem_source_triangleRep {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip) :
    (p, f p) ∈ V :=
  hc.subset_source ⟨hp, mem_ball_zero_iff.2 (hsmall p hp)⟩

/-- The frame is invertible. -/
theorem frame_comp_coframe_triangleRep {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip) :
    ((triangleRep Φ K f).frame p).comp ((triangleRep Φ K f).coframe p) =
        ContinuousLinearMap.id ℝ _ ∧
      ((triangleRep Φ K f).coframe p).comp ((triangleRep Φ K f).frame p) =
        ContinuousLinearMap.id ℝ _ := by
  have hi := hc.isInvertible _ (mem_source_triangleRep hc hsmall hp)
  exact ⟨ContinuousLinearMap.ext fun v => hi.self_apply_inverse v,
    ContinuousLinearMap.ext fun v => hi.inverse_apply_self v⟩

/-- **The frame on the edges.**  Pulled back to one point the chart family is one along a
constant disc, whose frame is the same there. -/
theorem frame_image_triangleRep [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ × ℝ} {T : Set X}
    (hp : p ∈ FloerAnalysis.triangleStrip) (hreal : f p ∈ realVectors d)
    (hedge : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) ∈ T ↔ w ∈ realVectors d) :
    (triangleRep Φ K f).frame p '' realVectors d =
      tangentVectors T ((triangleRep Φ K f).map p) := by
  have hG : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × (Fin d → ℂ) => (p, a.2) :=
    contDiff_const.prodMk contDiff_snd
  have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V := fun w hw => hc.subset_source ⟨hp, hw⟩
  have hpt := hmem _ (mem_ball_zero_iff.2 (hsmall p hp))
  have hfib : ∀ a : (ℝ × ℝ) × (Fin d → ℂ), (p, a.2) ∈ V →
      GLUB.fibreDeriv (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (p, a.2)) a =
        GLUB.fibreDeriv Φ (p, a.2) := fun a ha =>
    fibreDeriv_comp_base (g := fun _ => p) contDiff_const
      ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds ha)).mdifferentiableAt (by simp))
  have hd : TR.IsDiscChart T T (Φ (p, 0)) (Φ (p, 0))
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (p, a.2)) (fun a => Ψ (p, a.2))
      ((fun a : (ℝ × ℝ) × (Fin d → ℂ) => (p, a.2)) ⁻¹' V)
      ((fun a : (ℝ × ℝ) × X => (p, a.2)) ⁻¹' W) ρ 0 :=
    { radius_pos := hc.radius_pos
      time_nonneg := le_rfl
      isOpen_source := hc.isOpen_source.preimage hG.continuous
      isOpen_target := hc.isOpen_target.preimage (continuous_const.prodMk continuous_snd)
      subset_source := fun a ha => hmem _ ha.2
      contMDiffOn := hc.contMDiffOn.comp hG.contMDiff.contMDiffOn fun a ha => ha
      isInvertible := fun a ha => hfib a ha ▸ hc.isInvertible _ ha
      contMDiffOn_inverse := hc.contMDiffOn_inverse.comp
        (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun a ha => ha
      left_inv := fun a ha => hc.left_inv _ ha
      right_inv := fun a ha => hc.right_inv _ ha
      static_pos := fun a t ha _ _ => ⟨ha, rfl⟩
      static_neg := fun a t ha _ _ => ⟨ha, rfl⟩
      zero_pos := fun _ _ _ => rfl
      zero_neg := fun _ _ _ => rfl
      edge_zero := fun _ w hw => hedge w hw
      edge_one := fun _ w hw => hedge w hw }
  have h := Transverse.frame_image_chartRep (J := fun _ => K 0) (ξ := fun _ => f p) hd
    (p := p) hp.1 (hsmall p hp) hreal hedge
  have hF : (Transverse.chartRep (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (p, a.2))
      (fun _ => K 0) fun _ => f p).frame p = GLUB.fibreDeriv Φ (p, f p) :=
    (Transverse.frame_chartRep _ _ _ _).trans (hfib (p, f p) hpt)
  rw [hF] at h
  rw [map_triangleRep, frame_triangleRep]
  exact h

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
include hf

/-- **The frame is smooth** into the tangent bundle. -/
theorem contMDiffOn_triangleRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(triangleRep Φ K f).map a.1, (triangleRep Φ K f).frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ContactIndependence.triangleStrip ×ˢ univ) :=
  by
  have hT : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      fun a : (ℝ × ℝ) × (Fin d → ℂ) => a.2 := contDiff_snd.contMDiff
  have hTm := (hc.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    hc.isOpen_source.uniqueMDiffOn).congr fun q hq =>
      (tangentMapWithin_eq_tangentMap (hc.isOpen_source.uniqueMDiffWithinAt hq)
        ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hq)).mdifferentiableAt
          (by simp))).symm
  have hin : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
      ((a.1, f a.1), ((0 : ℝ × ℝ), a.2))) (ContactIndependence.triangleStrip ×ˢ univ) :=
    ((contDiffOn_fst.prodMk (hf.comp contDiffOn_fst fun a ha => ha.1)).prodMk
      (contDiffOn_const.prodMk contDiffOn_snd))
  exact (hTm.comp ((contMDiff_tangentBundleModelSpaceHomeomorph_symm
    (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (n := ∞)).comp_contMDiffOn hin.contMDiffOn)
    fun a ha => mem_source_triangleRep hc hsmall ha.1).congr fun a ha => rfl

omit hc [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The potential is smooth** where the coefficients in the chart are. -/
theorem contDiffOn_potential_triangleRep {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    ContDiffOn ℝ ∞ (triangleRep Φ K f).potential ContactIndependence.triangleStrip := by
  set S := ContactIndependence.triangleStrip
  have hS : UniqueDiffOn ℝ S := ((uniqueDiffOn_Icc zero_lt_one).prod
    uniqueDiffOn_univ).inter isOpen_ne
  have hin : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (S ×ˢ ball 0 ρ) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (S ×ˢ ball 0 ρ)
      (Punctured.puncturedStrip {(0 : ℝ)} ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨puncturedStrip_zero ▸ hq.1, mem_univ _, hq.2⟩
  obtain ⟨FA, hFA⟩ : ∃ FA : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ∀ q, FA q = GLUB.chartA Φ (fun _ => K (stripPoint q.1)) q := ⟨_, fun _ => rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ FB : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ,
      ∀ q, FB q = GLUB.chartB Φ (fun _ => K (stripPoint q.1)) q := ⟨_, fun _ => rfl⟩
  have hsA : ContDiffOn ℝ ∞ FA (S ×ˢ ball 0 ρ) := by
    refine (ContDiffOn.comp hab.contDiffOn_lead hin hmaps).congr fun q _ => ?_
    simp only [hFA, Function.comp_apply, triangleLead, trianglePoint,
      ← Orientation.stripPoint_eq_stripMap]
  have hsB : ContDiffOn ℝ ∞ FB (S ×ˢ ball 0 ρ) := by
    refine (ContDiffOn.comp hab.contDiffOn_zero hin hmaps).congr fun q _ => ?_
    simp only [hFB, Function.comp_apply, triangleZero, trianglePoint,
      ← Orientation.stripPoint_eq_stripMap]
  have hA := contDiffOn_fderiv_along hS hf hsmall hsA
  have hB := contDiffOn_fderiv_along hS hf hsmall hsB
  have hd : ContDiffOn ℝ ∞
      (fun p => fderivWithin ℝ f HeegaardFloer.strip p ((0 : ℝ), (1 : ℝ))) S :=
    ((hf.fderivWithin hS le_rfl).clm_apply contDiffOn_const).congr fun p hp => by
      rw [fderivWithin_congr_set]
      exact (nhdsWithin_eq_iff_eventuallyEq).1
        (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
          (isOpen_compl_singleton.mem_nhds hp.2))).symm
  refine contDiffOn_clm_apply.2 fun w => ?_
  have h1 := (((hA.clm_apply (contDiffOn_const (c := w))).clm_apply hd).add
    (hB.clm_apply (contDiffOn_const (c := w))))
  refine h1.congr fun p _ => ?_
  rw [potential_triangleRep]
  simp only [Transverse.chartPotential, hFA, hFB, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

/-- **The linearisation.**  Where the section solves the equation inside the triangle, the
operator of the representative is the linearised equation at its map. -/
theorem isTriangleLinearization_triangleRep (hK : IsSmoothTriangleFamily K)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f p (1, 0) +
      GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, f p) (fderiv ℝ f p (0, 1)) +
        GLUB.chartB Φ (fun _ => K (stripPoint p)) (p, f p) = 0) :
    IsTriangleLinearization (triangleRep Φ K f) K := by
  intro ξ hξ p hp
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ ContactIndependence.triangleStrip := fun q hq =>
    ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, fun h =>
      hq.1.1.ne' (by rw [mem_singleton_iff.1 h]; rfl)⟩
  have hn : ContactIndependence.triangleStrip ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) hI
  have hz := continuousOn_stripPoint_triangle.2 (hI hp)
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => K (stripPoint p) :=
    ⟨fun _ _ q w => hsq _ hz q w, hK.comp
      ((contMDiff_const.prodMk contMDiff_snd).contMDiffOn) fun a _ => ⟨hz, mem_univ _⟩⟩
  obtain ⟨J, hJd⟩ : ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, J = fun _ => K (stripPoint p) :=
    ⟨_, rfl⟩
  rw [← hJd] at hJ
  have heq' := heq p hp
  rw [← hJd] at heq'
  have h := isLinearizedAt_chartRep_of_triangleChart (J := J) hc hJ (hf.mono hI)
    (fun q hq => hsmall q (hI hq)) (hξ.1.2.1.mono hI) hp heq'
  have hJs : ∀ s : ℝ, J s = K (stripPoint p) := fun s => by rw [hJd]
  have hop : triangleOperator (triangleRep Φ K f) K ξ p = ContactIndependence.triangleWeight p •
      (Transverse.chartRep Φ J f).operator J ξ p := by
    have hps : p ∈ ContactIndependence.triangleStrip := hI hp
    rw [triangleOperator, if_pos hps, Transverse.operator_chartRep Φ J f ξ hps.1,
      potential_triangleRep]
    subst hJd
    rfl
  rw [hop, map_smul, frame_triangleRep_eq J, map_triangleRep_eq J]
  refine congrArg (ContactIndependence.triangleWeight p • ·) ?_
  have hC : ∀ (z : X) (w : Fin d → ℂ), familyInChart 𝓘(ℝ, Fin d → ℂ) K z (stripPoint p, w) =
      pathInChart 𝓘(ℝ, Fin d → ℂ) J z (p.1, w) := fun z w => by
    simp only [familyInChart, pathInChart, hJs]
    rfl
  simp only [StripRep.frameInChart, frame_triangleRep_eq J, hC, ← hJs p.1]
  rw [map_triangleRep_eq J]
  exact h

end FarFloer.Signs
