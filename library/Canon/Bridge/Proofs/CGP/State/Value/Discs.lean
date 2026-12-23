/-
Every surgery presentation has an induced colouring.
-/
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.CGP.PresentationMeridian
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Lemmas.CGP.PresentationMeridian

/-!
# The colouring induced on a presentation

Two flat meridian discs of one ribbon of a closed diagram have homologous boundaries in the
3-sphere off the diagram, so a class takes one value on their images in the manifold of a surgery
presentation.  Hence every class induces a colouring on every surgery presentation.

## Main results

* `RibbonGraphB.Diagram.IsMeridianDisc.loopHomologyClass_eq`: two discs of one ribbon.
* `CGP.IsSurgeryPresentation.exists_colouring`: the induced colouring exists.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Real Topology

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {r : Fin Λ.graph.ribbons}

/-- The columns of a determinant in Euclidean space. -/
private theorem det_columns (a b v : ℝ × ℝ × ℝ) :
    LinearMap.det ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 v) +
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 a) +
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 b))).toLinearMap =
      det3 a b v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, det3, Skein.ofCoords3_apply]
  ring

open Canon in
/-- **Two meridian discs of one ribbon** have homologous boundaries in the 3-sphere off the
diagram. -/
theorem IsMeridianDisc.loopHomologyClass_eq {p a b p' a' b' : ℝ × ℝ × ℝ}
    (hd : Λ.IsMeridianDisc r p a b) (hd' : Λ.IsMeridianDisc r p' a' b')
    {γ γ' : C(Circle, ↥(toSphereThree '' (Skein.ofCoords3 '' Λ.support))ᶜ)}
    (hγ : ∀ z : Circle, (γ z : SphereThree) =
      toSphereThree (Skein.ofCoords3 (p + (z : ℂ).re • a + (z : ℂ).im • b)))
    (hγ' : ∀ z : Circle, (γ' z : SphereThree) =
      toSphereThree (Skein.ofCoords3 (p' + (z : ℂ).re • a' + (z : ℂ).im • b'))) :
    loopHomologyClass γ = loopHomologyClass γ' := by
  obtain ⟨R⟩ := Λ.exists_realisation
  -- labels without meaning
  let Lab : Λ.graph.Labelling Unit (fun _ _ => Unit) :=
    { col := fun _ => ()
      lab := fun c => ⟨(Λ.graph.legs c false).map fun b => ((), Λ.graph.upward b true),
        (Λ.graph.legs c true).map fun b => ((), Λ.graph.upward b false), ()⟩
      bottom_eq := fun _ => rfl
      top_eq := fun _ => rfl }
  have hemb : IsEmbeddingOn (𝓡 3) Skein.ofCoords3 univ :=
    isEmbeddingOn_ofCoords3
  let U := (R.embedded Lab hemb (subset_univ _) Λ.not_isFree_empty).1
  have himg : U.image = Skein.ofCoords3 '' Λ.support := R.image_embedded Lab hemb _ _
  obtain ⟨e, he, hdom⟩ : ∃ e : U.Strand,
      R.strandRibbon Lab hemb (subset_univ _) Λ.not_isFree_empty e = r ∧
        Ioo (0 : ℝ) 1 ⊆ U.domain e := by
    cases ha : Λ.graph.annular r
    · refine ⟨Sum.inr ((Realisation.edgeIndex Λ).symm ⟨r, ha⟩), ?_, Ioo_subset_Icc_self⟩
      show ((Realisation.edgeIndex Λ) _).1 = r
      rw [Equiv.apply_symm_apply]
    · refine ⟨Sum.inl ((Realisation.loopIndex Λ).symm ⟨r, ha⟩), ?_, subset_univ _⟩
      show ((Realisation.loopIndex Λ) _).1 = r
      rw [Equiv.apply_symm_apply]
  set V := U.map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective
  -- each boundary is homologous to a meridian of the strand
  have key : ∀ (q u v : ℝ × ℝ × ℝ), Λ.IsMeridianDisc r q u v →
      ∀ δ : C(Circle, ↥(toSphereThree '' U.image)ᶜ), (∀ z : Circle, (δ z : SphereThree) =
        toSphereThree (Skein.ofCoords3 (q + (z : ℂ).re • u + (z : ℂ).im • v))) →
      ∃ μ : C(Circle, ↥(toSphereThree '' U.image)ᶜ),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' U.image)
          (fun t => toSphereThree (U.curve e t)) (U.domain e) μ ∧
          loopHomologyClass δ = loopHomologyClass μ := by
    rintro q u v ⟨s, hs, rfl, hmeet, hdet⟩ δ hδ
    set t₀ := dirParam (Λ.graph.dir r) s with ht₀
    have ht₀mem : t₀ ∈ Ioo (0 : ℝ) 1 := dirParam_mem_Ioo hs
    have hcurve : U.curve e =
        fun t => Skein.ofCoords3 (Λ.strand r (dirParam (Λ.graph.dir r) t)) :=
      funext fun t => by rw [R.curve_embedded, he]
    have hback : dirParam (Λ.graph.dir r) t₀ = s := dirParam_dirParam _ _
    let H : ℝ × ℝ → E3 := fun w => Skein.ofCoords3 (Λ.strand r s + w.1 • u + w.2 • v)
    have hH : ContDiff ℝ ∞ H := Skein.ofCoords3.contDiff.comp
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const))
    have hH0 : H 0 = U.curve e t₀ := by simp [H, hcurve, hback]
    have hdH : HasFDerivAt H (Skein.ofCoords3.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)) 0 :=
      Skein.ofCoords3.hasFDerivAt.comp 0
        (((hasFDerivAt_fst.smul_const u).const_add _).add (hasFDerivAt_snd.smul_const v))
    refine U.exists_meridian_of_disc rfl (hdom ht₀mem) ?_ hH hH0 ?_ ?_ (γ := δ) hδ
    · intro hm
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      rcases e with i | i
      · exact U.loop_notMem_coupon i t₀ c hc
      · exact U.edge_notMem_coupon i t₀ ht₀mem c hc
    · have h1 : HasDerivAt (fun t => Λ.strand r (dirParam (Λ.graph.dir r) t))
          (outward (Λ.graph.dir r) • deriv (Λ.strand r) s) t₀ := by
        have h := ((((Λ.strand_contDiff r).differentiable (by simp))
          (dirParam (Λ.graph.dir r) t₀)).hasDerivAt).scomp t₀
            (hasDerivAt_dirParam (Λ.graph.dir r) t₀)
        rwa [hback] at h
      have hcd : deriv (U.curve e) t₀ =
          Skein.ofCoords3 (outward (Λ.graph.dir r) • deriv (Λ.strand r) s) := by
        rw [hcurve]
        exact (Skein.ofCoords3.hasFDerivAt.comp_hasDerivAt t₀ h1).deriv
      have hu : fderiv ℝ H 0 (1, 0) = Skein.ofCoords3 u := by rw [hdH.fderiv]; simp
      have hv : fderiv ℝ H 0 (0, 1) = Skein.ofCoords3 v := by rw [hdH.fderiv]; simp
      rw [hcd, hu, hv, det_columns]
      exact hdet
    · intro w hw hm
      rw [himg, injective_ofCoords3.mem_set_image] at hm
      exact Prod.ext (hmeet _ _ hw hm).1 (hmeet _ _ hw hm).2
  revert γ γ'
  rw [← himg]
  intro γ γ' hγ hγ'
  obtain ⟨μ, hμ, h⟩ := key p a b hd γ hγ
  obtain ⟨μ', hμ', h'⟩ := key p' a' b' hd' γ' hγ'
  rw [h, h']
  have huniq : ∀ (K : Set SphereThree), V.image = K → ∀ {ν ν' : C(Circle, ↥Kᶜ)},
      IsMeridianLoop (ManifoldOrientation.sphere 3) K (V.curve e) (V.domain e) ν →
      IsMeridianLoop (ManifoldOrientation.sphere 3) K (V.curve e) (V.domain e) ν' →
      loopHomologyClass ν = loopHomologyClass ν' := by
    rintro K rfl ν ν' h1 h2
    exact V.loopHomologyClass_meridian_eq e h1 h2
  have hVc : V.curve e = fun t => toSphereThree (U.curve e t) :=
    funext fun t => EmbeddedRibbonGraph.curve_map _ _ _ _ e t
  exact huniq _ (EmbeddedRibbonGraph.image_map _ _ _ _) (hVc ▸ hμ) (hVc ▸ hμ')

end RibbonGraphB.Diagram

namespace CGP

open AlgebraicTopology Metric

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A : Type} [AddCommGroup A] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- The points of the graph are images of points of the diagram off the link. -/
theorem IsSurgeryPresentation.exists_of_mem_support (hp : IsSurgeryPresentation Tb φ Λ κ T)
    {y : M} (hy : y ∈ T.support) :
    ∃ q ∈ Λ.support, sphereChart q ∈ L.complement ∧ φ (sphereChart q) = y := by
  have hfig := hp.2.2.2
  rw [T.support_eq_figure] at hy
  change y ∈ Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1 at hy
  rw [hfig, RibbonGraphB.Figure.image_fst_union_iUnion_range] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hqs : q ∈ Λ.support := by
    rw [Λ.support_eq_figure]
    exact hq.imp (fun ⟨z, hz, e⟩ => ⟨z, hz.1, e⟩) id
  refine ⟨q, hqs, fun hL => ?_, rfl⟩
  rw [← hp.sphereImage_eq] at hL
  obtain ⟨x, hx, hxq⟩ := hL
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  rw [Knot.toSphereThree_eq_stereoInv, sphereChart_eq_stereoInv] at hxq
  have hqq : Λ.strand (κ i) s = q :=
    RibbonGraphB.injective_stereoInv_ofCoords3 hxq
  rcases hq with ⟨z, hz, rfl⟩ | hq
  · exact hz.2 i s hqq.symm
  · simp only [mem_iUnion, exists_prop] at hq
    obtain ⟨w, ⟨c, rfl⟩, q', hq'⟩ := hq
    have h3 : Λ.strand (κ i) (Int.fract s) = Λ.plaque c q' :=
      (Λ.strand_fract (hp.2.2.1 i).1 s).trans (hqq.trans hq'.symm)
    obtain ⟨e, top, hleg, -⟩ := Λ.strand_plaque (κ i) c (Int.fract s) q'
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ q'.2 h3
    exact Λ.graph.annular_not_leg _ _ _ _ (hp.2.2.1 i).1 hleg

open Canon in
/-- **Every surgery presentation has a colouring induced by the class.** -/
theorem IsSurgeryPresentation.exists_colouring (hp : IsSurgeryPresentation Tb φ Λ κ T)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1) :
    ∃ g : Fin Λ.graph.ribbons → A, IsPresentationColouring Tb φ Λ κ T w g := by
  choose p a b μ hd hμ using fun ρ => hp.exists_meridian ρ
  refine ⟨fun ρ => singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop (μ ρ)) w, hp,
    fun ρ p' a' b' hd' μ' hμ' => ?_⟩
  set K := toSphereThree '' (Skein.ofCoords3 '' Λ.support) with hK
  have hchart : ∀ q, sphereChart q = toSphereThree (Skein.ofCoords3 q) := fun q => by
    rw [Knot.toSphereThree_eq_stereoInv, sphereChart_eq_stereoInv]
  have hLK : ∀ q ∈ Kᶜ, q ∈ L.complement := fun q hq hL => by
    rw [← hp.sphereImage_eq] at hL
    obtain ⟨x, hx, rfl⟩ := hL
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact hq ⟨_, ⟨_, Λ.strand_mem_support_or (κ i) (Or.inl (hp.2.2.1 i).1), rfl⟩, rfl⟩
  have hmaps : ∀ q : ↥Kᶜ, φ q ∈ (T.support)ᶜ := fun q hq => by
    obtain ⟨x, hx, hxL, hxq⟩ := hp.exists_of_mem_support hq
    exact q.2 ⟨_, ⟨x, hx, rfl⟩,
      (hchart x).symm.trans (hp.1.injOn hxL (hLK q q.2) hxq)⟩
  have hcont : Continuous fun q : ↥Kᶜ => φ q :=
    hp.1.continuousOn.comp_continuous continuous_subtype_val fun q => hLK q q.2
  let j : C(↥Kᶜ, ↥(T.support)ᶜ) := ⟨fun q => ⟨φ q, hmaps q⟩, hcont.subtype_mk _⟩
  have hδ : ∀ (q u v : ℝ × ℝ × ℝ), Λ.IsMeridianDisc ρ q u v →
      ∃ δ : C(Circle, ↥Kᶜ), ∀ z : Circle, (δ z : SphereThree) =
        toSphereThree (Skein.ofCoords3 (q + (z : ℂ).re • u + (z : ℂ).im • v)) := by
    rintro q u v ⟨s, -, -, hmeet, -⟩
    have hoff : ∀ z : Circle,
        toSphereThree (Skein.ofCoords3 (q + (z : ℂ).re • u + (z : ℂ).im • v)) ∈ Kᶜ := by
      intro z
      rw [hK, mem_compl_iff, toSphereThree_injective.mem_set_image,
        RibbonGraphB.injective_ofCoords3.mem_set_image]
      intro hm
      have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        linarith
      obtain ⟨hx, hy⟩ := hmeet _ _ h1.le hm
      rw [hx, hy] at h1
      norm_num at h1
    exact ⟨⟨fun z => ⟨_, hoff z⟩, Continuous.subtype_mk
      (continuous_toSphereThree.comp (Skein.ofCoords3.continuous.comp (by fun_prop))) hoff⟩,
      fun z => rfl⟩
  obtain ⟨δ, hδ₁⟩ := hδ _ _ _ (hd ρ)
  obtain ⟨δ', hδ₂⟩ := hδ _ _ _ hd'
  obtain ⟨f, hf⟩ := singularCohomologyB.exists_loopHomologyHom j w
  beta_reduce
  rw [show μ' = j.comp δ' from ContinuousMap.ext fun z => Subtype.ext <| by
      show (μ' z : M) = φ (δ' z)
      rw [hμ', hδ₂, hchart],
    show μ ρ = j.comp δ from ContinuousMap.ext fun z => Subtype.ext <| by
      show (μ ρ z : M) = φ (δ z)
      rw [hμ, hδ₁, hchart],
    ← hf, ← hf, (hd').loopHomologyClass_eq (hd ρ) hδ₂ hδ₁]

end CGP

end
