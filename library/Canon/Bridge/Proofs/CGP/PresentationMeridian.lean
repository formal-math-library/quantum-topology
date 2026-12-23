/-
The colouring of a surgery presentation on the meridians of its link in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.PresentationClass
import Canon.Bridge.Proofs.CGP.PresentationGluing
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Graph.TransverseDisc
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# The class on the meridians of the link of a presentation

A meridian of an annulus of a surgery presentation, in the sense of ribbon graphs in space, is
homologous in the sphere off the link and the graph to the boundary of a flat meridian disc of the
annulus.  So the class takes the value of the colouring on its image in the manifold.

## Main results

* `CGP.IsSurgeryPresentation.evalLoop_meridian_eq_disc`
* `CGP.IsPresentationColouring.evalLoop_meridian_eq`
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace CGP

open AlgebraicTopology Metric

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The determinant with columns the images of three vectors is their determinant. -/
private theorem det_columns (a b v : ℝ × ℝ × ℝ) :
    LinearMap.det ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 v) +
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 a) +
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (Skein.ofCoords3 b))).toLinearMap =
      RibbonGraphB.det3 a b v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, RibbonGraphB.det3, Skein.ofCoords3_apply]
  ring

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A : Type} [AddCommGroup A] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1} {g : Fin Λ.graph.ribbons → A}

/-- The sphere image of the link of the annuli is the link of the presentation. -/
theorem IsSurgeryPresentation.sphereImage_eq (h : IsSurgeryPresentation Tb φ Λ κ T) :
    (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.sphereImage = L.carrier := by
  refine (Knot.sphereImage_eq_carrier_ofPeriodOne _ (Equiv.refl (Fin n))).trans ?_
  exact congrArg Knot.Link.carrier h.link_eq.symm

variable {α : Type*} {Coupon : List (Canon.TangleEnd α) → List (Canon.TangleEnd α) → Type*}

open Canon in
/-- The boundary of a flat meridian disc of an annulus has an image off the graph, on which a class
takes the value it has on the image of any meridian of the component. -/
theorem IsSurgeryPresentation.evalLoop_meridian_eq_disc [Nonempty α]
    (hp : IsSurgeryPresentation Tb φ Λ κ T) (w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1)
    (G : EmbeddedRibbonGraph α Coupon (𝓡 3) E3) (hG : G.numEnds = 0)
    (hdis : Disjoint (Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1).toLink.image G.image)
    (hcover : (Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1).toLink.image ∪ G.image =
      Skein.ofCoords3 '' Λ.support)
    (hT : (φ ∘ toSphereThree) '' G.image = T.support) (i : Fin n)
    {γ : C(Circle, ↥((Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1).toLink.image ∪ G.image)ᶜ)}
    (hγ : IsMeridianLoop (standardOrientation 3)
      ((Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1).toLink.image ∪ G.image)
      ((Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1).curve i) univ γ)
    {γ' : C(Circle, ↥(T.support)ᶜ)} (hγ' : ∀ z, (γ' z : M) = φ (toSphereThree (γ z)))
    {p a b : ℝ × ℝ × ℝ} (hdisc : Λ.IsMeridianDisc (κ i) p a b) :
    ∃ μ : C(Circle, ↥(T.support)ᶜ),
      (∀ z : Circle, (μ z : M) = φ (sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b))) ∧
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ') w =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w := by
  let F : SpatialFramedLink := Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1
  obtain ⟨s, hs, rfl, hmeet, hdet⟩ := hdisc
  rw [show Λ.graph.dir (κ i) = true from (hp.2.2.1 i).2.1] at hdet
  -- the link and the graph as one graph
  have hFimg : F.toFramedLink.image = F.toLink.image := by
    ext x
    simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, mem_iUnion,
      Canon.Link.image]
    constructor
    · rintro ⟨j, _, ⟨t, rfl⟩, rfl⟩
      exact ⟨j, t, rfl⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, _, ⟨t, rfl⟩, rfl⟩
  have hdis' : Disjoint
      (F.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => Classical.arbitrary α).1.image
      G.image := by
    rwa [FramedLink.image_toRibbonGraph, hFimg]
  let U := (F.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => Classical.arbitrary α).1.union
    G hdis'
  have hUimg : U.image = F.toLink.image ∪ G.image := by
    rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph, hFimg]
  have hUends : U.numEnds = 0 := by
    show (F.toFramedLink.toRibbonGraph _).1.numEnds + G.numEnds = 0
    rw [(F.toFramedLink.toRibbonGraph _).2, hG]
  let e : U.Strand := Sum.inl (Fin.castAdd G.numLoops i)
  have hcurve : U.curve e = F.curve i := funext fun t => by
    change (Fin.append (F.toFramedLink.toRibbonGraph (Coupon := Coupon) _).1.loop G.loop
      (Fin.castAdd G.numLoops i) t).proj = _
    exact congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 => (b t).proj)
      (Fin.append_left (F.toFramedLink.toRibbonGraph (Coupon := Coupon) _).1.loop G.loop i)
  -- the flat disc in space
  let H : ℝ × ℝ → E3 := fun u => Skein.ofCoords3 (Λ.strand (κ i) s + u.1 • a + u.2 • b)
  have hH : ContDiff ℝ ∞ H :=
    Skein.ofCoords3.contDiff.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const))
  have hH0 : H 0 = U.curve e s := by
    simp only [hcurve, H, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
    rfl
  have hdH : HasFDerivAt H (Skein.ofCoords3.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)) 0 :=
    Skein.ofCoords3.hasFDerivAt.comp 0
      (((hasFDerivAt_fst.smul_const a).const_add _).add (hasFDerivAt_snd.smul_const b))
  have hdet' : 0 < LinearMap.det
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv (U.curve e) s) +
        ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (0, 1)))).toLinearMap := by
    have hc : deriv (U.curve e) s = Skein.ofCoords3 (deriv (Λ.strand (κ i)) s) := by
      rw [hcurve]
      exact Λ.deriv_ofCoords3_strand (κ i) s
    have h1 : fderiv ℝ H 0 (1, 0) = Skein.ofCoords3 a := by rw [hdH.fderiv]; simp
    have h2 : fderiv ℝ H 0 (0, 1) = Skein.ofCoords3 b := by rw [hdH.fderiv]; simp
    rw [hc, h1, h2, det_columns]
    simpa [RibbonGraphB.outward] using hdet
  have honly : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 ≤ 1 → H u ∈ U.image → u = 0 := fun u hu hm => by
    rw [hUimg, hcover, RibbonGraphB.injective_ofCoords3.mem_set_image] at hm
    obtain ⟨h1, h2⟩ := hmeet _ _ hu hm
    exact Prod.ext h1 h2
  -- the complement in the sphere and its map to the manifold
  have hsph := hp.sphereImage_eq
  have hout : ∀ q : ↥(toSphereThree '' U.image)ᶜ,
      (q : SphereThree) ∈ L.complement := fun q hq => q.2 <|
    image_mono (subset_union_left.trans hUimg.ge) (hsph.ge hq)
  have hmaps : ∀ q : ↥(toSphereThree '' U.image)ᶜ,
      φ q ∈ (T.support)ᶜ := fun q hq => by
    rw [← hT] at hq
    obtain ⟨x, hx, hxq⟩ := hq
    have hxL : toSphereThree x ∈ L.complement := fun hm => by
      rw [← hsph] at hm
      exact hdis.notMem_of_mem_right hx (toSphereThree_injective.mem_set_image.1 hm)
    refine q.2 ?_
    rw [← hp.1.injOn hxL (hout q) hxq]
    exact mem_image_of_mem _ (hUimg.ge (Or.inr hx))
  have hcont : Continuous fun q : ↥(toSphereThree '' U.image)ᶜ => φ q := by
    obtain ⟨-, -, -, -, -, -, hsm, -⟩ := hp.1
    exact hsm.continuous.comp (continuous_subtype_val.subtype_mk hout)
  let j : C(↥(toSphereThree '' U.image)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun q => ⟨φ q, hmaps q⟩, hcont.subtype_mk _⟩
  -- the boundary of the disc and the meridian
  have hδmem : ∀ z : Circle, toSphereThree (H ((z : ℂ).re, (z : ℂ).im)) ∈
      (toSphereThree '' U.image)ᶜ := fun z hm => by
    have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      nlinarith [this]
    have := honly ((z : ℂ).re, (z : ℂ).im) hn.le (toSphereThree_injective.mem_set_image.1 hm)
    rw [Prod.mk_eq_zero] at this
    rw [this.1, this.2] at hn
    norm_num at hn
  let δ : C(Circle, ↥(toSphereThree '' U.image)ᶜ) :=
    ⟨fun z => ⟨_, hδmem z⟩,
      (continuous_toSphereThree.comp (hH.continuous.comp (by fun_prop))).subtype_mk _⟩
  obtain ⟨μ, hμ, hclass⟩ := U.exists_meridian_of_disc hUends (e := e) (t₀ := s) trivial
    (fun hm => U.loop_notMem_coupon _ s (mem_iUnion.1 hm).choose (mem_iUnion.1 hm).choose_spec)
    hH hH0 hdet' honly (γ := δ) (fun _ => rfl)
  let γS : C(Circle, ↥(toSphereThree '' U.image)ᶜ) :=
    ⟨fun z => ⟨toSphereThree (γ z), fun hm => (γ z).2
      (hUimg.le (toSphereThree_injective.mem_set_image.1 hm))⟩,
      (continuous_toSphereThree.comp
        (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  have hγS : IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' U.image)
      (fun t => toSphereThree (U.curve e t)) (U.domain e) γS :=
    hγ.map_isLocalDiffeomorph (o' := ManifoldOrientation.sphere 3)
      CircleSurgery.isLocalDiffeomorphAt_toSphereThree toSphereThree_injective
      preservesOrientationAt_toSphereThree
      (fun x => toSphereThree_injective.mem_set_image.trans (iff_of_eq (by rw [hUimg])))
      strictMono_id continuous_id (mapsTo_univ _ _)
      (fun t _ => congrArg toSphereThree (congrFun hcurve t).symm) fun _ => rfl
  let V := U.map contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective
  have huniq : ∀ (K : Set SphereThree), V.image = K → ∀ {ν ν' : C(Circle, ↥Kᶜ)},
      IsMeridianLoop (ManifoldOrientation.sphere 3) K (V.curve e) (V.domain e) ν →
      IsMeridianLoop (ManifoldOrientation.sphere 3) K (V.curve e) (V.domain e) ν' →
      loopHomologyClass ν = loopHomologyClass ν' := by
    rintro K rfl ν ν' h1 h2
    exact V.loopHomologyClass_meridian_eq e h1 h2
  have hVc : V.curve e = fun t => toSphereThree (U.curve e t) :=
    funext fun t => EmbeddedRibbonGraph.curve_map _ _ _ _ e t
  have hhom : loopHomologyClass γS = loopHomologyClass δ :=
    (huniq _ (EmbeddedRibbonGraph.image_map _ _ _ _) (hVc ▸ hγS) (hVc ▸ hμ)).trans hclass.symm
  obtain ⟨f, hf⟩ := singularCohomologyB.exists_loopHomologyHom j w
  refine ⟨j.comp δ, fun z => ?_, ?_⟩
  · show φ (toSphereThree (H ((z : ℂ).re, (z : ℂ).im))) = _
    rw [Knot.toSphereThree_eq_stereoInv, sphereChart_eq_stereoInv]
  · rw [show γ' = j.comp γS from ContinuousMap.ext fun z => Subtype.ext (hγ' z), ← hf γS, hhom,
      hf]

open Canon in
/-- **The class on the meridians of the link**: let the graph `G` in space, off the link of the
annuli, cover with it the drawing and be carried onto the points of `T`.  The class takes the
value of the colouring on the image of every meridian of a component of the link. -/
theorem IsPresentationColouring.evalLoop_meridian_eq [Nonempty α]
    (h : IsPresentationColouring Tb φ Λ κ T w g)
    (G : EmbeddedRibbonGraph α Coupon (𝓡 3) E3) (hG : G.numEnds = 0)
    (hdis : Disjoint (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image G.image)
    (hcover : (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image =
      Skein.ofCoords3 '' Λ.support)
    (hT : (φ ∘ toSphereThree) '' G.image = T.support) (i : Fin n)
    {γ : C(Circle, ↥((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image)ᶜ)}
    (hγ : IsMeridianLoop (standardOrientation 3)
      ((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).toLink.image ∪ G.image)
      ((Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1).curve i) univ γ)
    {γ' : C(Circle, ↥(T.support)ᶜ)} (hγ' : ∀ z, (γ' z : M) = φ (toSphereThree (γ z))) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ') w = g (κ i) := by
  obtain ⟨p, a, b, hdisc, -⟩ := Λ.exists_isMeridianDisc (κ i) isOpen_univ (subset_univ _)
  obtain ⟨μ, hμ₀, hμ⟩ := h.1.evalLoop_meridian_eq_disc w G hG hdis hcover hT i hγ hγ' hdisc
  exact hμ.trans
    (h.2 (κ i) p a b hdisc μ hμ₀)

end CGP
