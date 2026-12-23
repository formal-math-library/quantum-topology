/-
The class of a cobordism of the other part of the library in this library.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.CGP.State.ClassPullback
import Canon.Bridge.Proofs.CGP.State.Cobordism.StrandMeridian
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The class of a cobordism of the other part of the library in this library

Let a ribbon graph in the copy of the manifold of a cobordism of the other part of the library between
images of decorated surfaces cover the copy of its graph.  Minus the class of the cobordism, read
on the complement of that graph, restricts to the classes of the surfaces.  If the ribbons run
along strands in their directions and carry their colours, it satisfies the condition on
meridians, and if every strand passes a ribbon of its colour, the condition of admissibility.

## Main definitions

* `CGP.classBack`: the class.

## Main results

* `CGP.restrict_in_classBack`, `CGP.restrict_out_classBack`: its restrictions to the ends.
* `CGP.compatible_classBack`: its values on meridians.
* `CGP.admissible_classBack`: admissibility.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  (W : Canon.DecoratedCobordism S.toOther S'.toOther)
  {G : CobordismGraph (S := S) (S' := S')
    (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism)}

/-- The complement of a copy of the graph, read in the complement of the graph. -/
def backCompl (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    C(↥(G.support)ᶜ, W.Complement) :=
  ⟨fun v => ⟨(BordismB.ofOtherDiffeomorph W.bordism).symm v.1, fun h =>
      v.2 (hG.ge ⟨_, h, (BordismB.ofOtherDiffeomorph W.bordism).apply_symm_apply _⟩)⟩,
    ((BordismB.ofOtherDiffeomorph W.bordism).symm.continuous.comp
      continuous_subtype_val).subtype_mk _⟩

/-- The parametrisation of the incoming end is that of the other part of the library. -/
theorem inEnd_ofOther (x : S.surface.carrier) :
    (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).inEnd x =
      BordismB.ofOtherDiffeomorph W.bordism (W.bordism.inFace x) :=
  congrArg (fun t => BordismB.ofOtherDiffeomorph W.bordism (W.bordism.inCollar (x, t)))
    (Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; simp [Manifold.halfLineMk]; rfl))

/-- The parametrisation of the outgoing end is that of the other part of the library. -/
theorem outEnd_ofOther (x : S'.surface.carrier) :
    (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).outEnd x =
      BordismB.ofOtherDiffeomorph W.bordism (W.bordism.outFace x) :=
  congrArg (fun t => BordismB.ofOtherDiffeomorph W.bordism (W.bordism.outCollar (x, t)))
    (Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; simp [Manifold.halfLineMk]; rfl))

/-- The complement of the graph, read in the complement of the copy. -/
def frontCompl (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    C(W.Complement, ↥(G.support)ᶜ) :=
  ⟨fun v => ⟨BordismB.ofOtherDiffeomorph W.bordism v.1, fun h => by
      obtain ⟨z, hz, hzv⟩ := hG.le h
      exact v.2 ((BordismB.ofOtherDiffeomorph W.bordism).injective hzv ▸ hz)⟩,
    ((BordismB.ofOtherDiffeomorph W.bordism).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

/-- The two maps of complements are inverse to each other. -/
theorem backCompl_frontCompl
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    (v : W.Complement) : backCompl W hG (frontCompl W hG v) = v :=
  Subtype.ext ((BordismB.ofOtherDiffeomorph W.bordism).symm_apply_apply _)

/-- The base points correspond. -/
theorem mapsTo_backCompl
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    MapsTo (backCompl W hG) G.basePoints (Subtype.val ⁻¹' W.basePoints) := by
  rintro v (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
  · exact Or.inl ⟨x, hx, by
      show _ = (BordismB.ofOtherDiffeomorph W.bordism).symm v.1
      rw [← e, inEnd_ofOther, Diffeomorph.symm_apply_apply]⟩
  · exact Or.inr ⟨x, hx, by
      show _ = (BordismB.ofOtherDiffeomorph W.bordism).symm v.1
      rw [← e, outEnd_ofOther, Diffeomorph.symm_apply_apply]⟩

/-- **The class in this library**: minus the class of the cobordism, on the complement of the
copy of its graph. -/
def classBack (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    relativeCohomology ℤ ↥(G.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) G.basePoints 1 :=
  (relativeCohomology.equivOther G.basePoints).symm
    (-Canon.RelativeCohomologyOne.map (backCompl W hG) (mapsTo_backCompl W hG) W.omega)

/-- The class goes to minus the class of the cobordism. -/
theorem equivOther_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    relativeCohomology.equivOther G.basePoints (classBack W hG) =
      -Canon.RelativeCohomologyOne.map (backCompl W hG) (mapsTo_backCompl W hG) W.omega :=
  AddEquiv.apply_symm_apply _ _

/-- The values of the class on closed curves are minus those of the class of the cobordism. -/
theorem evalLoop_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    (γ : C(Circle, W.Complement)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (FundamentalGroup.circleLoop ((frontCompl W hG).comp γ)) (classBack W hG) =
      -Canon.RelativeCohomologyOne.toHomologyHom W.omega (Canon.loopHomologyClass γ) := by
  rw [← relativeCohomology.toHomologyHom_equivOther_loopHomologyClass, equivOther_classBack,
    map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
    Canon.singularHomologyMap_loopHomologyClass,
    show (backCompl W hG).comp ((frontCompl W hG).comp γ) = γ from
      ContinuousMap.ext fun z => backCompl_frontCompl W hG (γ z)]

/-- The class restricts along a parametrisation of an end. -/
private theorem isPullbackOn_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    {D : DecoratedSurface r} {face : D.surface.carrier → W.Carrier}
    {fin : D.surface.carrier →
      (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).carrier}
    (hfin : ∀ x, fin x = BordismB.ofOtherDiffeomorph W.bordism (face x))
    (hcont : Continuous face) (hmem : ∀ x ∉ MarkedPoint.pt '' D.marks, face x ∉ W.graph.image)
    (hbase : ∀ x ∈ range D.base, face x ∈ W.basePoints)
    (hres : ∀ (f : C(D.toOther.Punctured, W.Complement))
      (h : MapsTo f D.toOther.baseSet (Subtype.val ⁻¹' W.basePoints)),
      (∀ x, (f x : W.Carrier) = face x) →
        Canon.RelativeCohomologyOne.map f h W.omega = D.toOther.omega) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 fin
      D.cohomologyClass (classBack W hG) := by
  rw [relativeCohomology.isPullbackOn_iff_equivOther]
  let g : C(↥(MarkedPoint.pt '' D.marks)ᶜ, W.Complement) :=
    ⟨fun x => ⟨face x.1, hmem x.1 x.2⟩, (hcont.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' range D.base) (Subtype.val ⁻¹' W.basePoints) :=
    fun x hx => hbase x.1 hx
  have hfront : MapsTo ((frontCompl W hG).comp g) (Subtype.val ⁻¹' range D.base) G.basePoints :=
    fun x hx => (hbase x.1 hx).imp
      (fun ⟨z, hz, hzx⟩ => ⟨z, hz, (inEnd_ofOther W z).trans
        (congrArg (BordismB.ofOtherDiffeomorph W.bordism) hzx)⟩)
      (fun ⟨z, hz, hzx⟩ => ⟨z, hz, (outEnd_ofOther W z).trans
        (congrArg (BordismB.ofOtherDiffeomorph W.bordism) hzx)⟩)
  refine ⟨(frontCompl W hG).comp g, hfront, fun x => (hfin x.1).symm, ?_⟩
  let u : C(↥(MarkedPoint.pt '' D.marks)ᶜ, D.toOther.Punctured) :=
    ⟨fun x => ⟨x.1, fun h => x.2 (D.range_mark_pt.le h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hu : MapsTo u (Subtype.val ⁻¹' range D.base) D.toOther.baseSet := fun x hx => hx
  have h := hres (g.comp D.markCompl) (hg.comp D.mapsTo_markCompl) fun x => rfl
  have hback : ((backCompl W hG).comp ((frontCompl W hG).comp g)) =
      (g.comp D.markCompl).comp u :=
    ContinuousMap.ext fun x => (backCompl_frontCompl W hG (g x)).trans (Subtype.ext rfl)
  rw [equivOther_classBack, map_neg, Canon.RelativeCohomologyOne.map_map,
    Canon.RelativeCohomologyOne.map_congr hback _
      ((hg.comp D.mapsTo_markCompl).comp hu) _,
    ← Canon.RelativeCohomologyOne.map_map (h := hu) (h' := hg.comp D.mapsTo_markCompl), h]
  show -Canon.RelativeCohomologyOne.map u hu (-Canon.RelativeCohomologyOne.map D.markCompl _ _) = _
  rw [map_neg]
  refine (neg_neg (Canon.RelativeCohomologyOne.map u hu (Canon.RelativeCohomologyOne.map
    D.markCompl D.mapsTo_markCompl
      (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        D.cohomologyClass)))).trans ?_
  rw [Canon.RelativeCohomologyOne.map_map]
  exact Canon.RelativeCohomologyOne.map_id _

/-- **The class restricts to that of the incoming surface.** -/
theorem restrict_in_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).inEnd S.cohomologyClass
      (classBack W hG) :=
  isPullbackOn_classBack W hG (D := S) (inEnd_ofOther W) W.bordism.continuous_inFace
    (fun x hx => W.inFace_notMem_image (by rwa [S.points_toOther]))
    (fun x hx => Or.inl ⟨x, hx, rfl⟩) W.omega_inFace

/-- **The class restricts to that of the outgoing surface.** -/
theorem restrict_out_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).outEnd S'.cohomologyClass
      (classBack W hG) :=
  isPullbackOn_classBack W hG (D := S') (outEnd_ofOther W) W.bordism.continuous_outFace
    (fun x hx => W.outFace_notMem_image (by rwa [S'.points_toOther]))
    (fun x hx => Or.inr ⟨x, hx, rfl⟩) W.omega_outFace

/-- **The class gives the meridians of ribbons minus the degrees of the colours.**  Every ribbon
passes an inner parameter of a strand in the direction of the strand and has its colour. -/
theorem compatible_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    (hstrand : ∀ ρ : Fin G.diagram.graph.ribbons, ∃ (h : G.nhd.Nonempty) (e : W.graph.Strand)
      (s t : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ interior (W.graph.domain e) ∧
        G.chart h (G.diagram.strand ρ s) =
          BordismB.ofOtherDiffeomorph W.bordism (W.graph.curve e t) ∧
        (∃ a : ℝ, 0 < a ∧ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2)
          ((BordismB.ofOtherDiffeomorph W.bordism).symm ∘ G.chart h) (G.diagram.strand ρ s)
          (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s) =
            a • W.graph.velocity e t) ∧
        W.graph.strandColour e = Bridge.toOtherObj (G.diagram.colouring.ribbon ρ))
    (ρ : Fin G.diagram.graph.ribbons) :
    ∃ (h : G.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(G.support)ᶜ) (γ : Path y y),
      G.diagram.IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ G.nhd) ∧
      (∀ t : unitInterval, (γ t : (BordismB.ofOther (S := S.surface) (T := S'.surface)
          W.bordism).carrier) =
        G.chart h (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ (classBack W hG))
        (G.diagram.colouring.ribbon ρ) := by
  obtain ⟨h, e, s, t, hs, ht, hcurve, ⟨a, ha, hvel⟩, hcol⟩ := hstrand ρ
  set J := BordismB.ofOtherDiffeomorph W.bordism
  obtain ⟨hpN, u, v, hd, hn⟩ := G.exists_isMeridianDisc_strand ρ hs
  set p := G.diagram.strand ρ s
  set ψ : ℝ × ℝ × ℝ → W.Carrier := J.symm ∘ G.chart h with hψ'
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) ∞ ψ G.nhd :=
    J.symm.contMDiff.comp_contMDiffOn (G.contMDiffOn_chart h)
  have hinj : InjOn ψ G.nhd := J.symm.injective.comp_injOn (G.injOn_chart h)
  have hpos : ∀ q ∈ G.nhd, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.Orientation.ofOther W.bordism.orientation) ψ q :=
    fun q hq => (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      ((hψ.contMDiffAt (G.isOpen_nhd.mem_nhds hq)).mdifferentiableAt (by simp))).1
      (G.preservesAt_chart h q hq)
  obtain ⟨s', hs', hps', hdisc, hdet⟩ := id hd
  obtain rfl : s = s' := RibbonGraphB.Diagram.IsMeridianDisc.param_unique hs hs' hps'
  have honly : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      ψ (p + x • u + y • v) ∈ W.graph.image → x = 0 ∧ y = 0 := fun x y hxy hm => by
    refine hdisc x y hxy ?_
    by_contra hq'
    exact G.chart_notMem_support h (hn x y hxy) hq' (hG.ge ⟨_, hm, J.apply_symm_apply _⟩)
  have h1 : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linarith [this, sq (w : ℂ).re, sq (w : ℂ).im]
  let γ : C(Circle, W.Complement) :=
    ⟨fun w => ⟨ψ (p + (w : ℂ).re • u + (w : ℂ).im • v), fun hm => by
      obtain ⟨h2, h3⟩ := honly _ _ (h1 w).le hm
      exact Circle.coe_ne_zero w (Complex.ext h2 h3)⟩,
    (hψ.continuousOn.comp_continuous (by fun_prop) fun w => hn _ _ (h1 w).le).subtype_mk _⟩
  obtain ⟨μ, hμ, hclass⟩ := W.graph.exists_isMeridianLoop_of_chart (γ := γ)
    G.isOpen_nhd hψ hinj hpos ht hpN (by rw [hψ', Function.comp_apply, hcurve, J.symm_apply_apply])
    (inv_pos.2 ha) (by rw [hvel]; exact (inv_smul_smul₀ ha.ne' _).symm) hdet hn honly
    fun w => rfl
  refine ⟨h, p, u, v, _, FundamentalGroup.circleLoop ((frontCompl W hG).comp γ), hd, hn,
    fun τ => ?_, ?_⟩
  · show J (J.symm (G.chart h _)) = _
    rw [J.apply_symm_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · rw [evalLoop_classBack, neg_neg, hclass, ← Bridge.weightDegree_toOtherObj, ← hcol]
    have h := W.omega_meridian e μ
    rw [← Manifold.Orientation.toOther_ofOther W.bordism.orientation] at h
    exact h hμ

/-- **The components that miss the incoming end are admissible.**  Every strand has a point of a
ribbon of its colour. -/
theorem admissible_classBack
    (hG : G.support = BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image)
    (hcover : ∀ e : W.graph.Strand, ∃ (h : G.nhd.Nonempty)
      (ρ : Fin G.diagram.graph.ribbons) (s t : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
        t ∈ W.graph.domain e ∧ G.chart h (G.diagram.strand ρ s) =
          BordismB.ofOtherDiffeomorph W.bordism (W.graph.curve e t) ∧
        W.graph.strandColour e = Bridge.toOtherObj (G.diagram.colouring.ribbon ρ))
    (x : (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).carrier)
    (hx : Disjoint (connectedComponent x)
      (range (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).inEnd)) :
    (∃ (y : ↥(G.support)ᶜ) (γ : Path y y),
      (y : (BordismB.ofOther (S := S.surface) (T := S'.surface) W.bordism).carrier) ∈
        connectedComponent x ∧
      ∀ n : ℤ, relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        (classBack W hG) ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) (s : ℝ),
        s ∈ Ioo (0 : ℝ) 1 ∧ G.chart h (G.diagram.strand ρ s) ∈ connectedComponent x ∧
        Projective (G.diagram.colouring.ribbon ρ) := by
  set J := BordismB.ofOtherDiffeomorph W.bordism
  have hmap : ∀ y ∈ connectedComponent (J.symm x), J y ∈ connectedComponent x := fun y hy => by
    have := J.continuous.image_connectedComponent_subset (J.symm x) ⟨y, hy, rfl⟩
    rwa [Diffeomorph.apply_symm_apply] at this
  have hx' : Disjoint (connectedComponent (J.symm x)) W.bordism.inBoundary := by
    rw [Set.disjoint_left] at hx ⊢
    rintro _ hy ⟨z, rfl⟩
    exact hx (hmap _ hy) ⟨z, inEnd_ofOther W z⟩
  rcases W.admissible _ hx' with ⟨e, hproj, hmem⟩ | ⟨γ, hmem, hγ⟩
  · obtain ⟨h, ρ, s, t, hs, ht, hpt, hcol⟩ := hcover e
    refine Or.inr ⟨h, ρ, s, hs, hpt ▸ hmap _ ?_,
      (Bridge.projective_toOtherObj_iff _).1 (hcol ▸ hproj)⟩
    have hpre : _root_.IsPreconnected (W.graph.curve e '' W.graph.domain e) :=
      (show _root_.IsPreconnected (W.graph.domain e) by
        rcases e with i | i
        · exact isPreconnected_univ
        · exact isPreconnected_Icc).image _ (((Bundle.contMDiff_proj (IB := Canon.collarModel 2)
          (TangentSpace (Canon.collarModel 2) : W.Carrier → Type _)).comp_contMDiffOn
            (W.graph.contMDiffOn_band e)).continuousOn)
    rw [connectedComponent_eq hmem]
    exact hpre.subset_connectedComponent ⟨0, by
      rcases e with i | i
      · exact mem_univ _
      · exact ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨t, ht, rfl⟩
  · refine Or.inl ⟨_, FundamentalGroup.circleLoop ((frontCompl W hG).comp γ), hmap _ hmem,
      fun n hn => hγ (-n) ?_⟩
    rw [evalLoop_classBack, neg_eq_iff_eq_neg] at hn
    rw [hn, ← QuotientAddGroup.mk_neg]
    simp

end CGP

end
