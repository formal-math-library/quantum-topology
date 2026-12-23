/-
A computable surgery presentation of a compatible triple.
-/
import Canon.Bridge.Proofs.CGP.GraphTriple
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.State.Value.Discs
import Canon.Bridge.Proofs.CGP.PresentationOfGluing
import Canon.Bridge.Proofs.CGP.Torsion.ValueDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Computable

/-!
# Presentations from readings, and computable presentations

A triple read from space by a surgery on a framed link has a surgery presentation in the cube
whose colouring takes on the annuli over the link the values of the reading. Hence a connected
compatible triple with a class that is not integral on some closed curve has a computable surgery
presentation.

## Main results

* `CGP.exists_presentation_of_isReadBy`
* `CGP.exists_isComputablePresentation`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric RibbonGraphB

attribute [local instance] Bridge.weightRibbon

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X₀ : Canon.ClosedOrientedManifold 3}

open Canon in
/-- **A reading from space gives a presentation**, with the values of the reading on the annuli
over the link and every colour of the drawing. -/
theorem exists_presentation_of_isReadBy {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    (P : InManifold.Drawing (WeightModuleB r) o)
    {G₀ : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X₀.carrier} {hG₀ : G₀.numEnds = 0}
    {θ : singularHomology 1 ↥G₀.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hK : e '' G₀.image = P.graph.support)
    {w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hθ : ∀ (γ : C(Circle, ↥G₀.imageᶜ)) (γ' : C(Circle, ↥(P.graph.support)ᶜ)),
      (∀ z, (γ' z : M) = e (γ z)) → θ (loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w)
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    {G : SpaceRibbonGraph r} {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X₀.orientation τ ψ σ)
    (hR : ColouredTriple.IsReadBy ⟨X₀, G₀, hG₀, θ⟩ L ψ G g) :
    ∃ (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numComponents)
      (Tb : Knot.Tube Lk) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (κ : Fin L.numComponents → Fin Λ.graph.ribbons)
      (g' : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsPresentationColouring Tb φ Λ κ P.graph w g' ∧ (∀ i, ∃ j, g' (κ i) = g j) ∧
        ∀ ρ, ∃ ρ', Λ.colouring.ribbon ρ' = P.diagram.colouring.ribbon ρ := by
  classical
  have hcar : (ψ ∘ toSphereThree) '' G.1.image = G₀.image := by
    exact hR.carried.image_eq
  have hGoff : ∀ x ∈ G.1.image, x ∉ L.toLink.image := fun x hx h =>
    hR.disjoint.notMem_of_mem_left h hx
  have hinjext : ∀ x ∉ L.toLink.image, ∀ y ∉ L.toLink.image,
      e (ψ (toSphereThree x)) = e (ψ (toSphereThree y)) → x = y := fun x hx y hy h =>
    toSphereThree_injective (hg.exterior_injective
      (fun hm => hx (toSphereThree_injective.mem_set_image.1 hm))
      (fun hm => hy (toSphereThree_injective.mem_set_image.1 hm)) (e.injective h))
  have hGimg : G.1.image =
      {x | x ∉ L.toLink.image ∧ e (ψ (toSphereThree x)) ∈ P.graph.support} := by
    ext x
    refine ⟨fun hx => ⟨hGoff x hx, ?_⟩, fun ⟨hx, hxP⟩ => ?_⟩
    · rw [← hK, ← hcar]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    · rw [← hK, ← hcar] at hxP
      obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hxP
      rwa [← hinjext y (hGoff y hy) x hx hyx]
  obtain ⟨a, ha, v, e₁, D, ψ', Lk, Tb, Λ, κ, hpres, hDL, hDψ, hΛcurve, hΛsupp, hcol⟩ :=
    exists_presentation_of_covered he P hτ hg fun q hq => by
      have h : P.chart q ∈ e '' ((ψ ∘ toSphereThree) '' G.1.image) := by
        rw [hcar, hK, P.support_graph]
        exact mem_image_of_mem _ hq
      obtain ⟨_, ⟨x, hx, rfl⟩, hxq⟩ := h
      exact ⟨x, hGoff x hx, hxq⟩
  set F := L.moved ha v
  have hDs : ContDiff ℝ ∞ (D.toFun 1) := D.smooth_at 1
  have hDFimg : ∀ x, D.toFun 1 x ∈ F.toLink.image ↔ x ∈ L.toLink.image := fun x => by
    simp only [Link.image, mem_iUnion, mem_range]
    refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e₁ k, t, by rw [← hDL k t, hk]⟩⟩
    obtain ⟨k, rfl⟩ := e₁.surjective k
    exact ⟨k, t, D.injective_at 1 ((hDL k t).trans hk)⟩
  obtain ⟨g', hg'c⟩ := hpres.exists_colouring w
  refine ⟨Lk, Tb, _, Λ, κ, g', hg'c, fun i => ?_, hcol⟩
  -- the value on an annulus
  obtain ⟨j, hj⟩ := e₁.surjective i
  refine ⟨j, ?_⟩
  have hDimm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (D.toFun 1) x) := fun x => by
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (D.det_fderiv_pos 1 x).ne').injective
  let G' := G.1.map hDs.contMDiff (D.injective_at 1) hDimm
  have hG'img : G'.image = D.toFun 1 '' G.1.image := EmbeddedRibbonGraph.image_map _ _ _ _
  have hAlink : (Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image =
      F.toLink.image :=
    iUnion_congr fun k => congrArg range (funext fun t => by
      show Skein.ofCoords3 (Λ.strand (κ k) t) = _
      exact hΛcurve k t)
  have hdis : Disjoint (Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image
      G'.image := by
    rw [hAlink, hG'img]
    exact disjoint_left.2 fun y hy ⟨x, hx, hxy⟩ => hGoff x hx ((hDFimg x).1 (hxy ▸ hy))
  have hcover : (Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image ∪ G'.image =
      Skein.ofCoords3 '' Λ.support := by
    rw [hΛsupp, hAlink, hG'img, hGimg]
  have hT : ((fun y => e (ψ' y)) ∘ toSphereThree) '' G'.image = P.graph.support := by
    rw [hG'img, image_image, ← hK, ← hcar, image_image]
    exact image_congr fun x hx => congrArg e (hDψ x (hGoff x hx))
  -- a meridian of the component, pushed along
  have hLimg : L.toFramedLink.image = L.toLink.image := L.toFramedLink_image_eq
  have hdisU : Disjoint ((L.toFramedLink.toRibbonGraph
      (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => Bridge.toOtherObj (𝟙_ (WeightModuleB r))).1).image G.1.image := by
    rw [FramedLink.image_toRibbonGraph, hLimg]
    exact hR.disjoint
  let U := (L.toFramedLink.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => Bridge.toOtherObj (𝟙_ (WeightModuleB r))).1.union G.1 hdisU
  have hUimg : U.image = L.toLink.image ∪ G.1.image := by
    rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph, hLimg]
  have hUends : U.numEnds = 0 := by
    show (L.toFramedLink.toRibbonGraph _).1.numEnds + G.1.numEnds = 0
    rw [(L.toFramedLink.toRibbonGraph _).2, G.2]
  let s : U.Strand := Sum.inl (Fin.castAdd G.1.numLoops j)
  have hcurve : U.curve s = L.curve j := funext fun t => by
    change (Fin.append (L.toFramedLink.toRibbonGraph
      (Coupon := CouponColour (UnrolledWeightModule r)) _).1.loop G.1.loop
      (Fin.castAdd G.1.numLoops j) t).proj = _
    exact congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 => (b t).proj)
      (Fin.append_left (L.toFramedLink.toRibbonGraph
        (Coupon := CouponColour (UnrolledWeightModule r)) _).1.loop G.1.loop j)
  obtain ⟨γ₀, hγ₀⟩ := U.exists_isMeridianLoop hUends s
  let γR : C(Circle, ↥(L.toLink.image ∪ G.1.image)ᶜ) :=
    ⟨fun z => ⟨γ₀ z, fun h => (γ₀ z).2 (hUimg.ge h)⟩,
      (continuous_subtype_val.comp γ₀.continuous).subtype_mk _⟩
  have hγR : IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ G.1.image) (L.curve j) univ
      γR := by
    obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hγ₀
    refine ⟨χ, h1, h2, h3, fun x => ?_, hcurve ▸ h5, h6⟩
    rw [← hUimg]
    exact h4 x
  have hoffL : ∀ z, (γR z : E3) ∉ L.toLink.image := fun z h => (γR z).2 (Or.inl h)
  have hψc : Continuous fun z => ψ (toSphereThree (γR z)) :=
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := ψ)
      (hg.exterior_localDiffeomorph _ fun h =>
        hoffL z (toSphereThree_injective.mem_set_image.1 h)).contMDiffAt.continuousAt
      (continuous_toSphereThree.comp (continuous_subtype_val.comp γR.continuous)).continuousAt
  have hoffG₀ : ∀ z, ψ (toSphereThree (γR z)) ∈ G₀.imageᶜ := fun z h => by
    rw [← hcar] at h
    obtain ⟨x, hx, hxz⟩ := h
    refine (γR z).2 (Or.inr ?_)
    rwa [← hinjext x (hGoff x hx) _ (hoffL z) (congrArg e hxz)]
  let γY : C(Circle, ↥G₀.imageᶜ) :=
    ⟨fun z => ⟨ψ (toSphereThree (γR z)), hoffG₀ z⟩, hψc.subtype_mk _⟩
  let γM : C(Circle, ↥(P.graph.support)ᶜ) :=
    ⟨fun z => ⟨e (γY z), notMem_of_image_eq hK (γY z).2⟩,
      (e.continuous.comp (continuous_subtype_val.comp γY.continuous)).subtype_mk _⟩
  have himgD : ∀ x, D.toFun 1 x ∈ (Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image ∪
      G'.image ↔ x ∈ L.toLink.image ∪ G.1.image := fun x => by
    rw [hAlink, hG'img, mem_union, mem_union, hDFimg, (D.injective_at 1).mem_set_image]
  let γ : C(Circle, ↥((Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image ∪
      G'.image)ᶜ) :=
    ⟨fun z => ⟨D.toFun 1 (γR z), fun h => (γR z).2 ((himgD _).1 h)⟩,
      (hDs.continuous.comp (continuous_subtype_val.comp γR.continuous)).subtype_mk _⟩
  let Dd : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := D.toFun 1
      invFun := D.invFun 1
      left_inv := D.left_inv 1
      right_inv := D.right_inv 1
      contMDiff_toFun := hDs.contMDiff
      contMDiff_invFun := (D.smooth_inv_at 1).contMDiff }
  have hγ : IsMeridianLoop (standardOrientation 3)
      ((Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).toLink.image ∪ G'.image)
      ((Λ.annuliLink hpres.2.1 fun k => (hpres.2.2.1 k).1).curve i) univ γ := by
    refine hγR.map_isLocalDiffeomorph (o' := standardOrientation 3)
      Dd.isLocalDiffeomorph Dd.injective (D.preservesOrientationAt_toFun 1) himgD strictMono_id
      continuous_id (mapsTo_univ _ _) (fun t _ => ?_) fun _ => rfl
    show D.toFun 1 (L.curve j t) = Skein.ofCoords3 (Λ.strand (κ i) t)
    rw [hDL, hj, hΛcurve]
  rw [hR.degree j γR γY hγR fun _ => rfl, hθ γY γM fun _ => rfl]
  have : Nonempty (UnrolledWeightModule r) := ⟨Bridge.toOtherObj (𝟙_ (WeightModuleB r))⟩
  exact (hg'c.evalLoop_meridian_eq G' G.2 hdis hcover hT i hγ (γ' := γM)
    fun z => congrArg e (hDψ _ (hoffL z)).symm).symm

open Canon in
/-- **A connected compatible triple with a class that is not integral has a computable surgery
presentation.** -/
theorem exists_isComputablePresentation [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T w)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComputablePresentation T w Tb φ Λ κ g := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨R⟩ := P.diagram.exists_realisation
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple he P R
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  let Y : ColouredTriple r := ⟨X₀, (R.embedded (weightLabelling P.diagram.colouring)
    (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd P.diagram.not_isFree_empty).1,
    (R.embedded (weightLabelling P.diagram.colouring) (P.isEmbeddingOn_comp e.symm)
      P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩
  have hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
      ∀ m : ℤ, Y.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
    obtain ⟨γ, hγ⟩ := hw
    refine ⟨⟨fun z => ⟨e.symm (γ z), fun h => (γ z).2 (hK.le ⟨_, h, e.apply_symm_apply _⟩)⟩,
      (e.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
      fun m => ?_⟩
    · rw [show Y.omega = θ from rfl, hθ _ γ fun z => (e.apply_symm_apply _).symm]
      exact hγ m
  obtain ⟨L, τ, ψ, σ, G, g, hτ, hg, hR⟩ :=
    Y.exists_surgery_isReadBy (inferInstanceAs (ConnectedSpace X₀.carrier))
  rcases hR.exists_isReadBy_computable hg hτ hY hω with
    ⟨⟨s, hs⟩, hn⟩ | ⟨L', τ', ψ', σ', G', g', hn, hτ', hg', hR', hgI⟩
  · obtain ⟨Lk, Tb, φ, Λ, κ, k, hk, -, hcol⟩ :=
      exists_presentation_of_isReadBy he P hK hθ hτ hg hR
    refine ⟨_, Lk, Tb, φ, Λ, κ, k, hk, Or.inr ⟨hn, ?_⟩⟩
    rw [Diagram.Realisation.strandColour_embedded] at hs
    obtain ⟨ρ', hρ'⟩ := hcol (R.strandRibbon (weightLabelling P.diagram.colouring)
      (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd P.diagram.not_isFree_empty s)
    exact ⟨ρ', hρ' ▸ (Bridge.projective_toOtherObj_iff _).1 hs⟩
  · obtain ⟨Lk, Tb, φ, Λ, κ, k, hk, hval, -⟩ :=
      exists_presentation_of_isReadBy he P hK hθ hτ' hg' hR'
    refine ⟨_, Lk, Tb, φ, Λ, κ, k, hk, Or.inl ⟨hn, fun i m => ?_⟩⟩
    obtain ⟨j, hj⟩ := hval i
    rw [hj]
    exact hgI j m

end CGP

end
