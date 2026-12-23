/-
Recognising balls with one arc.
-/
import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Bridge.Proofs.CGP.State.Reflect.Surface
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.InSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallClass
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# Balls with one arc and one set of points

Two cobordisms from the empty surface which lie in space on one region, with the same boundary
values and each with one arc on the same points, are diffeomorphic when the fields of the arcs are
transversely homotopic and the class of the first is determined by its restriction to the
boundary.  The latter holds for the closed ball and the orthogonal arc.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_of_oneArc`
* `Canon.BallArc.eq_of_restriction_eq`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

/-- Two cobordisms from the empty surface with one arc each are diffeomorphic when in space they
have the same region, boundary values and arc, the fields are transversely homotopic and the
class of the first is determined by its restriction. -/
theorem isDiffeomorphic_of_oneArc {B B' : DecoratedCobordism (DecoratedSurface.empty r) S}
    (hw : B.weight = B'.weight)
    (hL : B.graph.numLoops = 0) (hE : B.graph.numEdges = 1) (hC : B.graph.numCoupons = 0)
    (hL' : B'.graph.numLoops = 0) (hE' : B'.graph.numEdges = 1) (hC' : B'.graph.numCoupons = 0)
    (i : Fin B.graph.numEdges) (i' : Fin B'.graph.numEdges)
    (hcol : B'.graph.edgeColour i' = B.graph.edgeColour i)
    {ι : B.Carrier → EuclideanSpace ℝ (Fin 3)} (hs : ContMDiff (collarModel 2) (𝓡 3) ∞ ι)
    (hinj : Injective ι) (hbij : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι x))
    {ι' : B'.Carrier → EuclideanSpace ℝ (Fin 3)} (hs' : ContMDiff (collarModel 2) (𝓡 3) ∞ ι')
    (hinj' : Injective ι') (hbij' : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι' x))
    {o : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hor : IsOrientationPreserving B.bordism.orientation o ι)
    (hor' : IsOrientationPreserving B'.bordism.orientation o ι')
    (hrange : range ι = range ι')
    (hout : ∀ y, ι (B.bordism.outFace y) = ι' (B'.bordism.outFace y))
    {c n : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hcd : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t ≠ 0) (hci : InjOn c (Icc 0 1))
    (hcι : ∀ t ∈ Icc (0 : ℝ) 1, ι (B.graph.curve (.inr i) t) = c t)
    (hnι : ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) ι (B.graph.curve (.inr i) t)
      (B.graph.band (.inr i) t).2 = n t)
    (himg : (fun t => ι' (B'.graph.curve (.inr i') t)) '' Icc (0 : ℝ) 1 = c '' Icc (0 : ℝ) 1)
    (h0 : ι' (B'.graph.curve (.inr i') 0) = c 0)
    (hhom : ∀ g : IntervalReparam,
      (∀ t ∈ Icc (0 : ℝ) 1, ι' (B'.graph.curve (.inr i') (g.toFun t)) = c t) →
      IsTransverselyHomotopic c n fun t =>
        differential (collarModel 2) (𝓡 3) ι' (B'.graph.curve (.inr i') (g.toFun t))
          (B'.graph.band (.inr i') (g.toFun t)).2)
    (hdet : ∀ a b : RelativeCohomologyOne B.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' B.basePoints),
      RelativeCohomologyOne.map B.outPunctured B.mapsTo_outPunctured a =
      RelativeCohomologyOne.map B.outPunctured B.mapsTo_outPunctured b → a = b) :
    B.IsDiffeomorphic B' := by
  have : Subsingleton (Fin B'.graph.numEdges) := by rw [hE']; infer_instance
  have : Subsingleton (Fin B.graph.numEdges) := by rw [hE]; infer_instance
  have : IsEmpty (Fin B.graph.numLoops) := by rw [hL]; infer_instance
  have : IsEmpty (Fin B.graph.numCoupons) := by rw [hC]; infer_instance
  -- the curve in space
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcurve : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (B'.graph.curve (.inr i')) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := collarModel 2)
      (TangentSpace (collarModel 2) : B'.Carrier → Type _)).comp_contMDiffOn
      (B'.graph.smooth_edge i')
  obtain ⟨γ, hγ, hγeq⟩ := exists_contDiff_eqOn_Icc zero_lt_one
    (hs'.comp_contMDiffOn hcurve).contDiffOn
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t =
      differential (collarModel 2) (𝓡 3) ι' (B'.graph.curve (.inr i') t)
        (B'.graph.velocity (.inr i') t) := fun t ht => by
    rw [← (hγ.differentiable (by simp) t).derivWithin (hI t ht), derivWithin_congr hγeq (hγeq ht)]
    have hc' := mfderiv_comp_mfderivWithin t
      ((hs' (B'.graph.curve (.inr i') t)).mdifferentiableAt (by simp))
      ((hcurve t ht).mdifferentiableWithinAt (by simp)) (hI t ht).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hc'
    rw [← fderivWithin_derivWithin]
    exact DFunLike.congr_fun hc' (1 : ℝ)
  have hγne : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0 := fun t ht e => by
    rw [hγd t ht] at e
    exact (B'.graph.independent_edge i' t ht).ne_zero 0
      ((hbij' _).1 (e.trans (map_zero _).symm))
  have hγinj : InjOn γ (Icc 0 1) := fun s hs₁ t ht e => by
    rw [hγeq hs₁, hγeq ht] at e
    exact congrArg Prod.snd
      (B'.graph.injOn_edge (x₁ := (i', s)) hs₁ (x₂ := (i', t)) ht (hinj' e))
  obtain ⟨rev, g, hg⟩ := exists_intervalReparam hc hγ hcd hγne hγinj
    (himg.symm.trans (image_congr fun t ht => (hγeq ht).symm))
  obtain rfl : rev = false := by
    cases rev
    · rfl
    have h1 := hg 0 (left_mem_Icc.2 zero_le_one)
    rw [g.map_zero, hγeq (left_mem_Icc.2 zero_le_one), comp_apply, h0] at h1
    simp only [↓reduceIte, sub_zero] at h1
    exact absurd (hci (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) h1) one_ne_zero
  have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht => g.mem_Icc ht
  replace hg : ∀ t ∈ Icc (0 : ℝ) 1, ι' (B'.graph.curve (.inr i') (g.toFun t)) = c t :=
    fun t ht => ((hg t ht).trans (hγeq (hgI t ht))).symm
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t = deriv g.toFun t • deriv γ (g.toFun t) :=
    fun t ht => by
    have h2 : HasDerivAt (γ ∘ g.toFun) (deriv g.toFun t • deriv γ (g.toFun t)) t :=
      (hγ.differentiable (by simp) _).hasDerivAt.scomp t
        (g.smooth.differentiable (by simp) t).hasDerivAt
    rw [← h2.hasDerivWithinAt.derivWithin (hI t ht),
      ← (hc.differentiable (by simp) t).derivWithin (hI t ht)]
    refine derivWithin_congr (fun s hs₁ => ?_) ?_
    · exact ((hγeq (hgI s hs₁)).trans (hg s hs₁)).symm
    · exact ((hγeq (hgI t ht)).trans (hg t ht)).symm
  -- the diffeomorphism
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv hs hinj hbij
    hs' hinj' hbij' hrange
  have hφd : ∀ x w, differential (collarModel 2) (𝓡 3) ι' (φ x)
      (differential (collarModel 2) (collarModel 2) φ x w) =
        differential (collarModel 2) (𝓡 3) ι x w := fun x w => by
    have hd := mfderiv_comp x ((hs' (φ x)).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
    rw [show ι' ∘ φ = ι from funext hφ] at hd
    exact (DFunLike.congr_fun hd w).symm
  have hφout : ∀ y, φ (B.bordism.outFace y) = B'.bordism.outFace y := fun y =>
    hinj' ((hφ _).trans (hout y))
  have hcur : ∀ t ∈ Icc (0 : ℝ) 1,
      φ (B.graph.curve (.inr i) t) = B'.graph.curve (.inr i') (g.toFun t) :=
    fun t ht => hinj' ((hφ _).trans ((hcι t ht).trans (hg t ht).symm))
  obtain ⟨F, hF⟩ := EmbeddedRibbonGraph.exists_carriesStrand_of_isTransverselyHomotopic
    (T := B.graph) (T' := B'.graph) (f := φ) hs' hbij' (i := i) (i' := i') (h := g) (c := c)
    (n := n) hc hcur hg
    (fun t ht => ⟨deriv g.toFun t, (g.deriv_pos t).ne', by
      rw [hgd t ht, hγd _ (hgI t ht)]⟩)
    (fun t ht => ((hφd _ _).trans (hnι t ht)).symm) (fun t _ => rfl) (hhom g hg)
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy φ B.graph B'.graph := by
    refine ⟨finCongr (hL.trans hL'.symm), finCongr (hE.trans hE'.symm),
      finCongr (hC.trans hC'.symm), isEmptyElim, fun j => ?_, isEmptyElim, isEmptyElim,
      isEmptyElim, fun j => ?_⟩
    · rw [Subsingleton.elim (finCongr (hE.trans hE'.symm) j) i', Subsingleton.elim j i]
      exact hcol
    · obtain rfl : j = i := Subsingleton.elim _ _
      rw [Subsingleton.elim (finCongr (hE.trans hE'.symm) _) i']
      exact ⟨g, F, hF⟩
  have himgφ : ∀ x ∈ B.graph.imageᶜ, φ x ∈ B'.graph.imageᶜ := fun x hx h => by
    obtain ⟨y, hy, e⟩ := hcarried.image_eq.symm.subset h
    exact hx (φ.injective e ▸ hy)
  let f : C(B.Complement, B'.Complement) :=
    ⟨fun z => ⟨φ z.1, himgφ z.1 z.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' B.basePoints) (Subtype.val ⁻¹' B'.basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, (hφout x).symm.trans (congrArg φ e)⟩
  have hφor : IsOrientationPreserving B.bordism.orientation B'.bordism.orientation φ := fun x => by
    have h1 : PreservesOrientationAt B.bordism.orientation o (ι' ∘ φ) x := by
      rw [show ι' ∘ φ = ι from funext hφ]
      exact hor x
    exact PreservesOrientationAt.of_comp_left (hor' (φ x)) h1
      ((hs' _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)
  refine ⟨hw, φ, hφor, fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    hφout, hcarried, f, hf, fun _ => rfl, hdet _ _ ?_⟩
  rw [map_outPunctured_omega, RelativeCohomologyOne.map_map]
  exact B'.omega_outFace _ _ fun y => hφout y.1

end Canon.DecoratedCobordism

namespace Canon.BallArc

open DecoratedSurface (gradingSphere)

/-- On a ball with the points of the orthogonal arc as graph a class is determined by its
restriction to the reflected sphere, however coloured. -/
theorem eq_of_restriction_eq {r : ℕ} [r.AtLeastTwo] {θ : UnrolledWeightModule.Recolouring r}
    {B : DecoratedCobordism (DecoratedSurface.empty r) ((gradingSphere r 0).reflect.recolour θ)}
    {ι : B.Carrier → EuclideanSpace ℝ (Fin 3)} (hcont : Continuous ι) (hinj : Injective ι)
    (hrange : range ι = closedBall 0 1) (hout : ∀ y, ι (B.bordism.outFace y) = Subtype.val y)
    (himg : ι '' B.graph.image = point '' Icc (0 : ℝ) 1)
    {c₀ c' : RelativeCohomologyOne B.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' B.basePoints)}
    (h : RelativeCohomologyOne.map B.outPunctured B.mapsTo_outPunctured c₀ =
      RelativeCohomologyOne.map B.outPunctured B.mapsTo_outPunctured c') : c₀ = c' := by
  let e : B.Carrier ≃ₜ domain.Space :=
    ((hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (hrange.trans domain.range_val.symm))).trans
      (domain.continuous_val.isClosedEmbedding domain.val_injective).isEmbedding.toHomeomorph.symm
  have he : ∀ x, domain.val (e x) = ι x := fun x =>
    congrArg Subtype.val
      ((domain.continuous_val.isClosedEmbedding
        domain.val_injective).isEmbedding.toHomeomorph.apply_symm_apply _)
  have hmem : ∀ x, x ∈ B.graph.image ↔ e x ∈ (graph r).image := fun x => by
    rw [mem_image, he, ← hinj.mem_set_image, himg]
    rfl
  have hface : ∀ y, e (B.bordism.outFace y) = bordism.outFace y := fun y =>
    domain.val_injective ((he _).trans ((hout y).trans (val_outFace y).symm))
  let u : C(B.Complement, (cobordism r).Complement) :=
    ⟨fun z => ⟨e z.1, fun hz => z.2 ((hmem _).2 hz)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let v : C((cobordism r).Complement, B.Complement) :=
    ⟨fun z => ⟨e.symm z.1, fun hz => z.2 (e.apply_symm_apply z.1 ▸ (hmem _).1 hz)⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hv : MapsTo v (Subtype.val ⁻¹' (cobordism r).basePoints)
      (Subtype.val ⁻¹' B.basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, hz⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, e.injective ((hface x).trans (hz.trans (e.apply_symm_apply _).symm))⟩
  have hu : MapsTo u (Subtype.val ⁻¹' B.basePoints)
      (Subtype.val ⁻¹' (cobordism r).basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, hz⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, (hface x).symm.trans (congrArg e hz)⟩
  have hvu : v.comp u = ContinuousMap.id _ :=
    ContinuousMap.ext fun z => Subtype.ext (e.symm_apply_apply _)
  have hpunct : v.comp (cobordism r).outPunctured = B.outPunctured :=
    ContinuousMap.ext fun y => Subtype.ext (e.injective
      ((e.apply_symm_apply _).trans (hface y.1).symm))
  have hback : ∀ a : RelativeCohomologyOne B.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' B.basePoints),
      a = RelativeCohomologyOne.map u hu (RelativeCohomologyOne.map v hv a) :=
    fun a => by
    rw [RelativeCohomologyOne.map_map,
      RelativeCohomologyOne.map_congr hvu (hv.comp hu) (mapsTo_id _), RelativeCohomologyOne.map_id]
  have hrestr : ∀ a : RelativeCohomologyOne B.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' B.basePoints), RelativeCohomologyOne.map (cobordism r).outPunctured
      (cobordism r).mapsTo_outPunctured (RelativeCohomologyOne.map v hv a) =
        RelativeCohomologyOne.map B.outPunctured B.mapsTo_outPunctured a := fun a => by
    rw [RelativeCohomologyOne.map_map]
    exact RelativeCohomologyOne.map_congr hpunct _ _ _
  rw [hback c₀, hback c']
  exact congrArg _ (eq_of_map_outPunctured_eq r ((hrestr c₀).trans (h.trans (hrestr c').symm)))

end Canon.BallArc

end
