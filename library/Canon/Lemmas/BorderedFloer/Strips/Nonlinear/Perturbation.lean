/-
Maps to the surface on deformed sources, tending to a given one.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedDeform
import Canon.Lemmas.BorderedFloer.Strips.Setup

/-!
# Perturbations of the surface projection of a curve

A perturbation is a sequence of parameters of deformation of the projection to the strip, tending
to zero, and of maps to the surface tending to the projection there, each solving the equation of a
curve on the deformed source in the coordinates of the fixed one and having the same boundary
conditions; the punctures at east infinity may vary.  In the adapted charts of the deformed sources
these maps solve the equation of a curve, and so they do in the coordinates of the discs of the
deformations.

## Main definitions

* `BorderedFloer.Strips.SolvesAt`: the equation on a deformed source at one point.
* `BorderedFloer.Strips.IsPerturbationFamily`: the sequences without the equation.
* `BorderedFloer.Strips.IsPerturbation`: the sequences.

## Main results

* `BorderedFloer.Strips.SolvesAt.contMDiffAt_adapted`,
  `BorderedFloer.Strips.SolvesAt.equation_adapted`: the curve in adapted charts.
* `BorderedFloer.Strips.SolvesAt.contMDiffAt_disc`,
  `BorderedFloer.Strips.SolvesAt.equation_disc`: the curve in the discs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

/-- The equation transported by a change of coordinate that intertwines the structures. -/
theorem mfderiv_comp_equation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {V : ℂ → S}
    {ψ : ℂ → ℂ} {z : ℂ} {A T : ℂ →L[ℝ] ℂ} (hV : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V (ψ z))
    (hψ : DifferentiableAt ℝ ψ z)
    (hT : ∀ a, fderiv ℝ ψ z (Complex.I * a) = T (fderiv ℝ ψ z a))
    (heq : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V (ψ z) (T w) =
      A (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V (ψ z) w)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (V ∘ ψ) z Complex.I =
      A (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (V ∘ ψ) z (1 : ℂ)) := by
  rw [mfderiv_comp z hV hψ.mdifferentiableAt, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V (ψ z) (fderiv ℝ ψ z Complex.I) =
    A (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V (ψ z) (fderiv ℝ ψ z 1))
  rw [← mul_one Complex.I, hT]
  exact heq _

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X]
  -- an adapted structure; declared first, so that the fixed one is the instance
  {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type} [Fintype κ]

variable (H) in
/-- In every chart of the fixed source in which `p` is inside, the map `f` is smooth at `p` and
solves there the equation of a curve for `J` on the source deformed by `b`. -/
def SolvesAt (D : DeformationData v ι κ) (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (b : D.Parameter)
    (f : X → H.Surface) (p : X) : Prop :=
  ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
    param e z = p → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ param e) z ∧ ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) z
          (pulledStructure (fun a => D.deform b (param e a)) z w) =
        J (D.deform b (param e z)).re (f (param e z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) z w)

variable (H) in
/-- Parameters of deformation tending to zero and maps to the surface tending to `u`, with the
boundary conditions, the punctures of `u` at the ends and the punctures `E n` at east infinity,
and structures split over `V` that tend to `P₀`. -/
structure IsPerturbationFamily (D : DeformationData v ι κ) (V : Set H.Surface)
    (P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (u : X → H.Surface) (Pm Pp : Set X) (E : ℕ → Set X)
    (P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (b : ℕ → D.Parameter)
    (U : ℕ → X → H.Surface) : Prop where
  /-- The structures are split over a neighbourhood of the puncture. -/
  split : V ∈ 𝓝 H.puncture ∧ P₀ ∈ H.structuresSplitOver V ∧
    ∀ n, P n ∈ H.structuresSplitOver V
  /-- They converge. -/
  tendsto_structure : Tendsto P atTop (𝓝 P₀)
  /-- The parameters tend to zero. -/
  tendsto_param : Tendsto b atTop (𝓝 0)
  /-- The maps converge. -/
  tendsto : ∀ q, Tendsto (fun a : ℕ × X => U a.1 a.2) (atTop ×ˢ 𝓝 q) (𝓝 (u q))
  /-- They are continuous. -/
  continuous : ∀ n, Continuous (U n)
  /-- They agree with `u` at the punctures at the ends. -/
  eq_of_puncture : ∀ n, EqOn (U n) u (Pm ∪ Pp)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ n q, U n q = H.puncture ↔ q ∈ E n
  /-- These are on the boundary. -/
  subset_boundary : ∀ n, E n ⊆ (𝓡∂ 2).boundary X
  /-- The boundary conditions. -/
  boundary : ∀ n, ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E n),
    ((v q).re = 1 ∧ U n q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ U n q ∈ H.betaSet)

variable (H) in
/-- A family of which every term solves the equation of a curve on its deformed source. -/
structure IsPerturbation (D : DeformationData v ι κ) (V : Set H.Surface)
    (P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (u : X → H.Surface) (Pm Pp : Set X) (E : ℕ → Set X)
    (P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (b : ℕ → D.Parameter)
    (U : ℕ → X → H.Surface) : Prop extends IsPerturbationFamily H D V P₀ u Pm Pp E P b U where
  /-- Inside they are smooth and solve the equation on the deformed source. -/
  holomorphic : ∀ n, ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target}
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (U n ∘ param e) s ∧ ∀ z ∈ s, ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e) z
          (pulledStructure (fun a => D.deform (b n) (param e a)) z w) =
        P n (D.deform (b n) (param e z)).re (U n (param e z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e) z w)

namespace IsPerturbation

variable {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp : Set X} {E : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter}
  {U : ℕ → X → H.Surface}

/-- Every term solves the equation everywhere. -/
theorem solvesAt (hU : IsPerturbation H D V P₀ u Pm Pp E P b U) (n : ℕ) (p : X) :
    SolvesAt H D (P n) (b n) (U n) p := fun e he z hz ht _ =>
  ⟨(hU.holomorphic n e he).1.contMDiffAt (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨hz, ht⟩), (hU.holomorphic n e he).2 z ⟨hz, ht⟩⟩

variable [BorderedRiemannSurface X] [Fintype ι] {c : D.Parameter}

section Change

variable (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D c))
  {e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he' : e' ∈ C.atlas) {z : ℂ}
  (hz : 0 < z.im) (ht : ofComplex z ∈ e'.target)
include hC he' hz ht

omit [Fintype ι] in
/-- Through a point inside of an adapted chart passes a chart of the fixed source, with the two
changes smooth and inverse to each other. -/
theorem exists_change :
    ∃ e ∈ cs.atlas, 0 < (coord e (param e' z)).im ∧
      ofComplex (coord e (param e' z)) ∈ (e.symm ≫ₕ e').source ∧
      ContDiffAt ℝ ∞ (fun a => coord e (param e' a)) z ∧
      param e (coord e (param e' z)) = param e' z ∧
      (∀ f : X → H.Surface, f ∘ param e' =ᶠ[𝓝 z]
        (f ∘ param e) ∘ fun a => coord e (param e' a)) ∧
      ∀ a, fderiv ℝ (fun a => coord e (param e' a)) z
        (fderiv ℝ (fun a => coord e' (param e a)) (coord e (param e' z)) a) = a := by
  have hmax : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := hC.subset_maximalAtlas he'
  set e := chartAt (EuclideanHalfSpace 2) (param e' z)
  have he : e ∈ cs.atlas := chart_mem_atlas _ _
  have hme : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := IsManifold.subset_maximalAtlas he
  have hq : param e' z ∈ e.source := mem_chart_source _ _
  set T := {a : ℂ | 0 < a.im ∧ ofComplex a ∈ (e'.symm ≫ₕ e).source}
  have hzT : z ∈ T := ⟨hz, ht, hq⟩
  have hTo : IsOpen T := isOpen_inner e' e
  set z₁ := coord e (param e' z)
  have hz₁ : 0 < z₁.im := im_change_pos hmax hme hzT
  have hsrc : ofComplex z₁ ∈ (e.symm ≫ₕ e').source := by
    refine ⟨(coord_mem_half e hq).2, ?_⟩
    show e.symm (ofComplex z₁) ∈ e'.source
    rw [show e.symm (ofComplex z₁) = param e' z from param_coord e hq]
    exact e'.map_target ht
  refine ⟨e, he, hz₁, hsrc,
    (contDiffOn_change hmax hme).contDiffAt (hTo.mem_nhds hzT), param_coord e hq,
    fun f => ?_, fun a => ?_⟩
  · filter_upwards [hTo.mem_nhds hzT] with a ha
    simp [Function.comp_apply, param_coord e (show param e' a ∈ e.source from ha.2.2)]
  · have hd : DifferentiableAt ℝ (fun a => coord e' (param e a)) z₁ :=
      ((contDiffOn_change hme hmax).contDiffAt ((isOpen_inner e e').mem_nhds ⟨hz₁, hsrc⟩)
        ).differentiableAt (by simp)
    have hback : coord e' (param e z₁) = z := by
      rw [param_coord e hq, coord_param e' ⟨hz.le, ht⟩]
    have hd' : DifferentiableAt ℝ (fun a => coord e (param e' a)) (coord e' (param e z₁)) := by
      rw [hback]
      exact ((contDiffOn_change hmax hme).contDiffAt (hTo.mem_nhds hzT)).differentiableAt (by simp)
    have hev : (fun a => coord e (param e' a)) ∘ (fun a => coord e' (param e a)) =ᶠ[𝓝 z₁] id := by
      filter_upwards [(isOpen_inner e e').mem_nhds ⟨hz₁, hsrc⟩] with a ha
      show coord e (param e' (coord e' (param e a))) = a
      rw [param_coord e' (show param e a ∈ e'.source from ha.2.2),
        coord_param e ⟨ha.1.le, ha.2.1⟩]
    have h := fderiv_comp z₁ hd' hd
    rw [hev.fderiv_eq, fderiv_id, hback] at h
    exact (DFunLike.congr_fun h a).symm

end Change

section Disc

variable (i : ι) {ζ : ℂ} (hζ : ζ ∈ ball 0 (D.cut i).rIn)
include hζ

omit [Fintype ι] [Fintype κ] in
/-- Through a point of an inner disc passes a chart of the source with holomorphic change. -/
theorem exists_disc_change :
    ∃ e ∈ cs.atlas, ∃ z₁ : ℂ, 0 < z₁.im ∧ ofComplex z₁ ∈ e.target ∧
      param e z₁ = (D.disc i).symm ζ ∧ coord e ((D.disc i).symm ζ) = z₁ ∧
      ContDiffAt ℝ ∞ (fun a => coord e ((D.disc i).symm a)) ζ ∧
      DifferentiableAt ℂ (fun a => coord e ((D.disc i).symm a)) ζ ∧
      ∀ f : X → H.Surface, f ∘ (D.disc i).symm =ᶠ[𝓝 ζ]
        (f ∘ param e) ∘ fun a => coord e ((D.disc i).symm a) := by
  set T := D.disc i
  have hmem : ∀ a ∈ ball (0 : ℂ) (D.cut i).rIn, a ∈ T.target := fun a ha =>
    D.closedBall_subset i (closedBall_subset_closedBall (D.cut i).rIn_lt_rOut.le
      (ball_subset_closedBall ha))
  set e := chartAt (EuclideanHalfSpace 2) (T.symm ζ)
  have he : e ∈ cs.atlas := chart_mem_atlas _ _
  have hq : T.symm ζ ∈ e.source := mem_chart_source _ _
  set N := ball (0 : ℂ) (D.cut i).rIn ∩ T.symm ⁻¹' e.source
  have hNo : IsOpen N := (T.continuousOn_symm.mono fun a ha => hmem a ha).isOpen_inter_preimage
    isOpen_ball e.open_source
  have hpos : ∀ a ∈ N, 0 < (coord e (T.symm a)).im := fun a ha =>
    (coord_im_nonneg e _).lt_of_ne' fun h => D.inside i _ (T.map_target (hmem a ha.1))
      ((coord_im_eq_zero_iff he ha.2).1 h)
  have hdiff : ∀ a ∈ N, DifferentiableAt ℂ (fun a => coord e (T.symm a)) a := fun a ha => by
    have hp : param e (coord e (T.symm a)) = T.symm a := param_coord e ha.2
    obtain ⟨hd, hd'⟩ := D.holomorphic i e he _ (hpos a ha) (coord_mem_half e ha.2).2
      (hp.symm ▸ T.map_target (hmem a ha.1))
    refine (hd.hasDerivAt.of_local_left_inverse ((continuousOn_coord e).continuousAt
      (e.open_source.mem_nhds ha.2) |>.comp (T.continuousAt_symm (hmem a ha.1))) hd'
      ?_).differentiableAt
    filter_upwards [hNo.mem_nhds ha] with a' ha'
    show T (param e (coord e (T.symm a'))) = a'
    rw [param_coord e ha'.2, T.right_inv (hmem a' ha'.1)]
  exact ⟨e, he, coord e (T.symm ζ), hpos ζ ⟨hζ, hq⟩, (coord_mem_half e hq).2, param_coord e hq,
    rfl, ((DifferentiableOn.contDiffOn (fun a ha => (hdiff a ha).differentiableWithinAt) hNo
      ).restrict_scalars ℝ).contDiffAt (hNo.mem_nhds ⟨hζ, hq⟩), hdiff ζ ⟨hζ, hq⟩,
    fun f => eventually_of_mem (hNo.mem_nhds ⟨hζ, hq⟩) fun a ha => by
      simp [Function.comp_apply, param_coord e (show T.symm a ∈ e.source from ha.2), T]⟩

end Disc

end IsPerturbation

namespace SolvesAt

variable [BorderedRiemannSurface X] [Fintype ι] {D : DeformationData v ι κ}
  {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {c : D.Parameter} {f : X → H.Surface}

section Adapted

variable {Pm Pp : Set X} (hv : StripCover.IsStripMap v Pm Pp) (hb : D.IsRegular c)
  (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D c))
  {e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he' : e' ∈ C.atlas) {z : ℂ}
  (hz : 0 < z.im) (ht : ofComplex z ∈ e'.target) (h : SolvesAt H D J c f (param e' z))
include hC he' hz ht h

omit [Fintype ι] in
/-- In adapted charts the map is smooth at the point. -/
theorem contMDiffAt_adapted : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ param e') z := by
  obtain ⟨e, he, hz₁, hsrc, hψ, hpe, hev, -⟩ := IsPerturbation.exists_change hC he' hz ht (H := H)
  exact ((h e he _ hz₁ hsrc.1 hpe).1.comp z hψ.contMDiffAt).congr_of_eventuallyEq (hev f)

include hv hb in
/-- **In adapted charts the map solves the equation of a curve.** -/
theorem equation_adapted :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e') z Complex.I =
      J (D.deform c (param e' z)).re (f (param e' z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e') z (1 : ℂ)) := by
  obtain ⟨e, he, hz₁, hsrc, hψ, hpe, hev, hinv⟩ :=
    IsPerturbation.exists_change hC he' hz ht (H := H)
  set ψ : ℂ → ℂ := fun a => coord e (param e' a)
  have hint := fun w => D.fderiv_change_pulledStructure hv hb hC he he' hz₁ hsrc w
  have hsurj : ∀ a, ∃ w, fderiv ℝ (fun a => coord e' (param e a)) (ψ z) w = a := by
    have hinj : Function.Injective (fderiv ℝ (fun a => coord e' (param e a)) (ψ z)) :=
      Function.LeftInverse.injective hinv
    exact fun a => LinearMap.surjective_of_injective
      (f := (fderiv ℝ (fun a => coord e' (param e a)) (ψ z) : ℂ →ₗ[ℝ] ℂ)) hinj a
  obtain ⟨hsm, heq⟩ := h e he _ hz₁ hsrc.1 hpe
  rw [(hev f).mfderiv_eq]
  refine mfderiv_comp_equation
    (T := pulledStructure (fun a => D.deform c (param e a)) (ψ z))
    (hsm.mdifferentiableAt (by simp)) (hψ.differentiableAt (by simp)) (fun a => ?_) fun w => ?_
  · obtain ⟨w, rfl⟩ := hsurj a
    rw [← hint w, hinv, hinv]
  · rw [← hpe]
    exact heq w

end Adapted

section Disc

variable (i : ι) {ζ : ℂ} (hζ : ζ ∈ ball 0 (D.cut i).rIn)
  (h : SolvesAt H D J c f ((D.disc i).symm ζ))
include hζ h

omit [Fintype ι] in
/-- In an inner disc the map is smooth. -/
theorem contMDiffAt_disc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ (D.disc i).symm) ζ := by
  obtain ⟨e, he, z₁, hz₁, ht, hp, rfl, hψ, -, hev⟩ :=
    IsPerturbation.exists_disc_change (H := H) i hζ
  exact ((h e he _ hz₁ ht hp).1.comp ζ hψ.contMDiffAt).congr_of_eventuallyEq (hev f)

omit [Fintype ι] in
/-- **In an inner disc the map solves the equation of a curve** over the unfolding. -/
theorem equation_disc :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (D.disc i).symm) ζ Complex.I =
      J (D.value i + unfolding (D.cut i) (D.order i) (c.1 i) ζ).re (f ((D.disc i).symm ζ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ (D.disc i).symm) ζ (1 : ℂ)) := by
  obtain ⟨e, he, z₁, hz₁, ht, hp, rfl, hψ, hψd, hev⟩ :=
    IsPerturbation.exists_disc_change (H := H) i hζ
  have hmem : ζ ∈ (D.disc i).target := D.closedBall_subset i
    (closedBall_subset_closedBall (D.cut i).rIn_lt_rOut.le (ball_subset_closedBall hζ))
  have hinner : param e (coord e ((D.disc i).symm ζ)) ∈ D.inner := by
    rw [hp]
    exact mem_iUnion.2 ⟨i, (D.disc i).map_target hmem, by
      rw [mem_preimage, (D.disc i).right_inv hmem]; exact hζ⟩
  have hstd : ∀ w : ℂ, pulledStructure (fun a => D.deform c (param e a))
      (coord e ((D.disc i).symm ζ)) w = Complex.I * w :=
    pulledStructure_of_wirtingerBar_eq_zero (wirtinger_of_differentiableAt
      (D.differentiableAt_deform_inner c he hz₁ ht hinner)).2
  have hval : D.value i + unfolding (D.cut i) (D.order i) (c.1 i) ζ =
      D.deform c ((D.disc i).symm ζ) := by
    rw [D.deform_of_mem c ((D.disc i).map_target hmem), (D.disc i).right_inv hmem]
  obtain ⟨hsm, heq⟩ := h e he _ hz₁ ht hp
  rw [(hev f).mfderiv_eq, hval]
  refine mfderiv_comp_equation
    (T := pulledStructure (fun a => D.deform c (param e a)) (coord e ((D.disc i).symm ζ)))
    (hsm.mdifferentiableAt (by simp)) (hψ.differentiableAt (by simp)) (fun a => ?_) fun w => ?_
  · rw [hstd, hψd.fderiv_restrictScalars ℝ]
    simp [mul_assoc]
  · have := heq w
    rwa [hp] at this

end Disc

end SolvesAt

end BorderedFloer.Strips
