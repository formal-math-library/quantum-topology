/-
A drawing read off a surgery link gives a surgery presentation, and presentations exist.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.State.Value.Link
import Canon.Bridge.Proofs.CGP.State.Value.Pullback
import Canon.Bridge.Proofs.CGP.Torsion.ValueDiagram
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Mathlib.Order.CompletePartialOrder

/-!
# Surgery presentations of drawn graphs

A drawing in a manifold, in any category of colours, whose points are images of points off a framed
link under a surgery gluing is presented in the cube: the link and the pulled back drawing are
placed in the cube by an isotopy of space.

## Main results

* `CGP.exists_presentation_of_covered`: the presentation, with the isotopy that places it.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace CGP

open Metric RibbonGraphB

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The determinant of a linear map of space read in coordinates. -/
private theorem det3_coords3 (A : E3 →L[ℝ] E3) :
    det3 (Knot.coords3 (A (Skein.ofCoords3 (1, 0, 0))))
      (Knot.coords3 (A (Skein.ofCoords3 (0, 1, 0))))
      (Knot.coords3 (A (Skein.ofCoords3 (0, 0, 1)))) = LinearMap.det A.toLinearMap := by
  have h : ∀ i : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i =
      Skein.ofCoords3 ((![(1, 0, 0), (0, 1, 0), (0, 0, 1)] : Fin 3 → ℝ × ℝ × ℝ) i) := fun i => by
    ext j
    fin_cases i <;> fin_cases j <;> simp [Skein.ofCoords3_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, h]
  simp [det3, Knot.coords3_apply]
  ring

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X₀ : Canon.ClosedOrientedManifold 3}

open Canon in
/-- **A drawing off a surgery link gives a presentation**: a scaled translate of the link and the
pulled back drawing in the cube, with an isotopy of space that carries the exteriors onto each
other. -/
theorem exists_presentation_of_covered {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    (P : InManifold.Drawing C o) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X₀.orientation τ ψ σ)
    (hcov : ∀ q ∈ P.diagram.support,
      ∃ x ∉ L.toLink.image, e (ψ (toSphereThree x)) = P.chart q) :
    ∃ (a : ℝ) (ha : a ≠ 0) (v : E3) (e₁ : Fin L.numComponents ≃ Fin L.numComponents)
      (D : AmbientIsotopy) (ψ' : SphereThree → X₀.carrier)
      (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numComponents)
      (Tb : Knot.Tube Lk) (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin L.numComponents → Fin Λ.graph.ribbons),
      IsSurgeryPresentation Tb (fun y => e (ψ' y)) Λ κ P.graph ∧
      (∀ i t, D.toFun 1 (L.curve i t) = (L.moved ha v).curve (e₁ i) t) ∧
      (∀ x ∉ L.toLink.image, ψ' (toSphereThree (D.toFun 1 x)) = ψ (toSphereThree x)) ∧
      (∀ i t, Skein.ofCoords3 (Λ.strand (κ i) t) = (L.moved ha v).curve i t) ∧
      Skein.ofCoords3 '' Λ.support = (L.moved ha v).toLink.image ∪ D.toFun 1 ''
        {x | x ∉ L.toLink.image ∧ e (ψ (toSphereThree x)) ∈ P.graph.support} ∧
      ∀ ρ, ∃ ρ', Λ.colouring.ribbon ρ' = P.diagram.colouring.ribbon ρ := by
  classical
  set d := P.diagram with hd
  have hinjext : ∀ x ∉ L.toLink.image, ∀ y ∉ L.toLink.image,
      e (ψ (toSphereThree x)) = e (ψ (toSphereThree y)) → x = y := fun x hx y hy h =>
    toSphereThree_injective (hg.exterior_injective
      (fun hm => hx (toSphereThree_injective.mem_set_image.1 hm))
      (fun hm => hy (toSphereThree_injective.mem_set_image.1 hm)) (e.injective h))
  obtain ⟨Θ, V, hΘ, hV, hsV, hΘinj, hΘdet, hΘmap⟩ := exists_pullback he P hg hcov
  have hinjext : ∀ x ∉ L.toLink.image, ∀ y ∉ L.toLink.image,
      e (ψ (toSphereThree x)) = e (ψ (toSphereThree y)) → x = y := fun x hx y hy h =>
    toSphereThree_injective (hg.exterior_injective
      (fun hm => hx (toSphereThree_injective.mem_set_image.1 hm))
      (fun hm => hy (toSphereThree_injective.mem_set_image.1 hm)) (e.injective h))
  have hΘd : ∀ q, DifferentiableAt ℝ Θ q := fun q => hΘ.differentiable (by simp) q
  have hΘi : ∀ q ∈ V, Injective (fderiv ℝ Θ q) := fun q hq =>
    injective_of_det3_pos _ (hΘdet q hq)
  -- placed in the cube
  obtain ⟨a, ha, v, e₁, D, τ', ε, ψ', σ', hε, hcube, hline, hpos, hg', hDL, hDψ, hDS, hup⟩ :=
    exists_placed_gluing hτ hg (f := fun c q => Θ (d.plaque c q))
      (fun c => hΘ.comp (d.plaque_contDiff c))
      (fun c q hq => by
        intro x y hxy
        rw [fderiv_comp_space (hΘd _) ((d.plaque_contDiff c).differentiable (by simp) q),
          fderiv_comp_space (hΘd _) ((d.plaque_contDiff c).differentiable (by simp) q)] at hxy
        exact d.plaque_immersion c q hq (hΘi _ (hsV (d.plaque_mem_support c hq)) hxy))
      (fun c c' q hq q' hq' h => d.plaque_injective c c' q q' hq hq'
        (hΘinj (hsV (d.plaque_mem_support c hq)) (hsV (d.plaque_mem_support c' hq')) h))
      (fun c q hq => (hΘmap _ (hsV (d.plaque_mem_support c hq))).1)
      ((d.isCompact_support.image_of_continuousOn
        ((Skein.ofCoords3.continuous.comp hΘ.continuous).continuousOn)))
  set F := L.moved ha v
  have hDs : ContDiff ℝ ∞ (D.toFun 1) := D.smooth_at 1
  have hDFimg : ∀ x, D.toFun 1 x ∈ F.toLink.image ↔ x ∈ L.toLink.image := fun x => by
    simp only [Link.image, mem_iUnion, mem_range]
    refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e₁ k, t, by rw [← hDL k t, hk]⟩⟩
    obtain ⟨k, rfl⟩ := e₁.surjective k
    exact ⟨k, t, D.injective_at 1 ((hDL k t).trans hk)⟩
  set Θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun q => Knot.coords3 (D.toFun 1 (Skein.ofCoords3 (Θ q))) with hΘ'
  have hofΘ' : ∀ q, Skein.ofCoords3 (Θ' q) = D.toFun 1 (Skein.ofCoords3 (Θ q)) := fun q =>
    Skein.ofCoords3_coords3 _
  have hΘ's : ContDiff ℝ ∞ Θ' :=
    Knot.coords3.contDiff.comp (hDs.comp (Skein.ofCoords3.contDiff.comp hΘ))
  have hΘ'd : ∀ q, fderiv ℝ Θ' q =
      (Knot.coords3.comp ((fderiv ℝ (D.toFun 1) (Skein.ofCoords3 (Θ q))).comp
        (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3))).comp (fderiv ℝ Θ q) := fun q =>
    ((Knot.coords3.hasFDerivAt.comp _ (((hDs.differentiable (by simp) _).hasFDerivAt).comp _
      (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3).hasFDerivAt)).comp q (hΘd q).hasFDerivAt).fderiv
  have hΘ'det : ∀ q ∈ V, 0 < det3 (fderiv ℝ Θ' q (1, 0, 0)) (fderiv ℝ Θ' q (0, 1, 0))
      (fderiv ℝ Θ' q (0, 0, 1)) := fun q hq => by
    rw [hΘ'd]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    have h := det3_map (Knot.coords3.comp ((fderiv ℝ (D.toFun 1) (Skein.ofCoords3 (Θ q))).comp
      (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3))) (fderiv ℝ Θ q (1, 0, 0))
      (fderiv ℝ Θ q (0, 1, 0)) (fderiv ℝ Θ q (0, 0, 1))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
    rw [h, det3_coords3]
    exact mul_pos (D.det_fderiv_pos 1 _) (hΘdet q hq)
  have hΘ'inj : InjOn Θ' d.support := fun q hq q' hq' h =>
    hΘinj (hsV hq) (hsV hq') (injective_ofCoords3 (D.injective_at 1 (Knot.coords3_injective h)))
  have hface : ∀ top, ∀ b ∈ (if top then Boundary.empty else Boundary.empty :
      Boundary (C)).pts,
      ∀ᶠ q in 𝓝 ((b.1.1, b.1.2, level top) : ℝ × ℝ × ℝ), Θ' q = q := fun top b hb => by
    cases top <;> simp [Boundary.empty] at hb
  let R := d.mapSpace hΘ's hΘ'inj
    (fun q hq _ => hDS _ (mem_image_of_mem _ hq)) hface
    (fun ρ s hs => by
      have h := d.framing_independent ρ s hs
      rw [LinearIndependent.pair_iff] at h ⊢
      intro p q hpq
      refine h p q (injective_of_det3_pos _ (hΘ'det _ (hsV (d.strand_mem_support ρ hs))) ?_)
      rw [map_add, map_smul, map_smul, map_zero, hpq])
    (fun c q hq => hΘ'det _ (hsV (d.plaque_mem_support c hq)))
    (fun c q hq => by
      rw [← fderiv_comp_space (hΘ's.differentiable (by simp) _)
        ((d.plaque_contDiff c).differentiable (by simp) q)]
      exact hup c q hq)
  have hRs : R.support = Θ' '' d.support := d.support_mapSpace _ _ _ _ _ _ _
  obtain ⟨A, κa, ⟨hκa, hκs⟩, hAc, hann, hcs⟩ :=
    Diagram.exists_annuli F (𝟙_ C) hcube
  have hAs : Skein.ofCoords3 '' A.support = F.toLink.image := by
    ext x
    simp only [Link.image, Diagram.support, mem_iUnion, mem_range, mem_image, mem_union]
    constructor
    · rintro ⟨q, ⟨ρ, t, -, rfl⟩ | ⟨k, -⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := hκs ρ
        exact ⟨i, t, (hcs i t).1.symm⟩
      · exact hAc.false k |>.elim
    · rintro ⟨i, t, rfl⟩
      exact ⟨A.strand (κa i) (Int.fract t), Or.inl ⟨κa i, _, ⟨Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩, rfl⟩, by rw [A.strand_fract (hann i).1]; exact (hcs i t).1⟩
  have hdisj : Disjoint R.support A.support := disjoint_left.2 fun p hp hpA => by
    rw [hRs] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h := hAs.le (mem_image_of_mem _ hpA)
    rw [hofΘ', hDFimg] at h
    exact (hΘmap q (hsV hq)).1 h
  have hempty : (Boundary.empty : Boundary (C)).pts =
      (Boundary.empty : Boundary (C)).pts ∪
        (Boundary.empty : Boundary (C)).pts := by simp [Boundary.empty]
  let Λ := R.union A hdisj hempty hempty
  let κ : Fin F.numComponents → Fin Λ.graph.ribbons := fun i => Fin.natAdd _ (κa i)
  have hstrand : ∀ i, Λ.strand (κ i) = A.strand (κa i) ∧
      Λ.framing (κ i) = A.framing (κa i) ∧ Λ.graph.annular (κ i) = A.graph.annular (κa i) ∧
      Λ.graph.dir (κ i) = A.graph.dir (κa i) := fun i => by
    simp [Λ, κ, Diagram.union]
  -- the presentation
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg'' : F.toLink.IsSurgeryGluing o₀.toOther τ' ψ' σ' := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves o e := (Manifold.Orientation.preserves_toOther_iff o₀ o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg'' hpos).comp_diffeomorph
    e he'
  have hΘψ : ∀ q ∈ V, e (ψ' (sphereChart (Θ' q))) = P.chart q := fun q hq => by
    rw [sphereChart_eq_stereoInv, hofΘ', ← Knot.toSphereThree_eq_stereoInv,
      hDψ _ (hΘmap q hq).1]
    exact (hΘmap q hq).2
  have hRfig : R.figure = d.figure.map Θ' := d.figure_mapSpace _ _ _ _ _ _ _
  have hfst : ∀ z ∈ d.figure.1, z.1 ∈ d.support := fun z hz => by
    rw [d.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩
  have hfilter : ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) = R.figure := by
    show _ = (R.figure.1, R.figure.2)
    rw [show Λ.figure = R.figure ⊔ A.figure from R.figure_union A hdisj hempty hempty]
    refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl hz, fun i s hzi => ?_⟩⟩) ?_
    · rintro ⟨hz | ⟨ρ, s, -, c₁, -, c₂, -, c₃, rfl⟩, hne⟩
      · exact hz
      · obtain ⟨i, rfl⟩ := hκs ρ
        exact absurd (congrFun (hstrand i).1 s).symm (hne i s)
    · rw [(hstrand i).1, ← A.strand_fract (hann i).1] at hzi
      refine disjoint_left.1 hdisj (by rw [R.support_eq_figure]; exact Or.inl ⟨z, hz, rfl⟩) ?_
      rw [hzi]
      exact A.strand_mem_support _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · have h2 : A.figure.2 = ∅ := range_eq_empty _
      show R.figure.2 ∪ A.figure.2 = R.figure.2
      rw [h2, union_empty]
  have hfig : P.graph.figure = Figure.image (𝓡 3) ((fun y => e (ψ' y)) ∘ sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) := by
    rw [hfilter, hRfig, InManifold.Drawing.figure_graph]
    refine (Figure.image_map_of_eventuallyEq d.figure (fun z _ => hΘ's.differentiable (by simp) _)
      (fun z hz => ?_) (fun z hz => ?_) fun q hq p => ?_).symm
    · have hzV := hsV (hfst z hz)
      have hsc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) sphereChart (Θ' z.1) := by
        rw [show sphereChart = fun p => Knot.stereoInv (Skein.ofCoords3 p) from
          funext sphereChart_eq_stereoInv]
        exact (contMDiff_stereoInv_ofCoords3 _).mdifferentiableAt (by simp)
      have hψ' : MDifferentiableAt (𝓡 3) (𝓡 3) ψ' (sphereChart (Θ' z.1)) := by
        refine (hg'.exterior_localDiffeomorph _ fun hm => ?_).mdifferentiableAt (by simp)
        rw [sphereChart_eq_stereoInv, ← Knot.toSphereThree_eq_stereoInv, hofΘ'] at hm
        exact (hΘmap _ hzV).1 ((hDFimg _).1 (toSphereThree_injective.mem_set_image.1 hm))
      exact ((e.mdifferentiable (by simp) _).comp _ hψ').comp _ hsc
    · filter_upwards [hV.mem_nhds (hsV (hfst z hz))] with p hp
      exact hΘψ p hp
    · refine hΘψ _ (hsV ?_)
      rw [d.support_eq_figure]
      exact Or.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)
  have hpres : IsSurgeryPresentation (Knot.Tube.ofPeriodOne hg''.tubes (Equiv.refl _)).toSphere
      (fun y => e (ψ' y)) Λ κ P.graph := by
    refine ⟨hmap, (Fin.natAdd_injective _ _).comp hκa,
      fun i => ⟨(hstrand i).2.2.1.trans (hann i).1, (hstrand i).2.2.2.trans (hann i).2, ε, hε,
        fun s k hk => ?_⟩, hfig⟩
    rw [sphereChart_eq_stereoInv, map_add, map_smul, (hstrand i).1, (hstrand i).2.1,
      (hcs i s).1, (hcs i s).2, ← hline i s k hk]
    show _ = Knot.stereoInv (τ' i ((2 * π)⁻¹ * (2 * π * s), (k : ℂ)))
    rw [inv_mul_cancel_left₀ (by positivity)]
  refine ⟨a, ha, v, e₁, D, ψ', _, _, Λ, κ, hpres, hDL, hDψ,
    fun i t => by rw [(hstrand i).1]; exact (hcs i t).1, ?_, fun ρ => ⟨Fin.castAdd _ ρ, ?_⟩⟩
  swap
  · simp [Λ, R, Diagram.union, Diagram.mapSpace, Colouring.sum]
  have hpre : Skein.ofCoords3 '' (Θ '' d.support) =
      {x | x ∉ L.toLink.image ∧ e (ψ (toSphereThree x)) ∈ P.graph.support} := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨(hΘmap q (hsV hq)).1, ?_⟩
      rw [(hΘmap q (hsV hq)).2, P.support_graph]
      exact mem_image_of_mem _ hq
    · rintro ⟨hx, hxP⟩
      rw [P.support_graph] at hxP
      obtain ⟨q, hq, hqx⟩ := hxP
      exact ⟨_, mem_image_of_mem _ hq, (hinjext _ hx _ (hΘmap q (hsV hq)).1
        (hqx.symm.trans (hΘmap q (hsV hq)).2.symm)).symm⟩
  rw [show Λ.support = R.support ∪ A.support from R.support_union A hdisj hempty hempty,
    image_union, hAs, hRs, union_comm, ← hpre, image_image, image_image, image_image]
  simp only [hofΘ']
  rfl

end CGP

end
