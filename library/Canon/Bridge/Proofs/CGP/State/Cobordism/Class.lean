/-
The class of a decorated cobordism in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.ClassPullback
import Canon.Bridge.Proofs.CGP.State.Cobordism.StrandMeridian
import Canon.Bridge.Proofs.CGP.State.Cobordism.MeridianUnique
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The class of a decorated cobordism in the other part of the library

The class of a decorated cobordism goes to minus itself on the complement of a copy of the graph,
read in the other part of the library.  It restricts to the classes of the images of the two surfaces.  If a
graph of the other part of the library covers that copy, with strands that run along the ribbons in their
directions and carry their colours, the new class gives every strand's meridian the degree of its
colour, and the components that miss the incoming end are admissible.

The statements are over any such graph, and are the last fields of the image of the cobordism.

## Main definitions

* `CGP.DecoratedCobordism.classOther`: the class.

## Main results

* `CGP.DecoratedCobordism.map_inFace_classOther`, `CGP.DecoratedCobordism.map_outFace_classOther`:
  its restrictions to the ends.
* `CGP.DecoratedCobordism.weightDegree_classOther_meridian`: its values on meridians.
* `CGP.DecoratedCobordism.admissible_classOther`: admissibility.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} (M : DecoratedCobordism S T)

variable {K : Set M.toBordismB.toOther.carrier}

/-- The complement of a copy of the graph, read in the complement of the graph. -/
def imageCompl (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) '' M.graph.support) : C(↥Kᶜ,
    ↥(M.graph.support)ᶜ) :=
  ⟨fun v => ⟨(BordismB.toOtherDiffeomorph M.toBordismB).symm v.1, fun h => v.2 (hK.ge ⟨_, h,
      (BordismB.toOtherDiffeomorph M.toBordismB).apply_symm_apply _⟩)⟩,
    ((BordismB.toOtherDiffeomorph M.toBordismB).symm.continuous.comp
        continuous_subtype_val).subtype_mk _⟩

/-- The base points of the two ends in the complement of a copy of the graph. -/
abbrev otherBasePoints : Set ↥Kᶜ :=
  Subtype.val ⁻¹' (M.toBordismB.toOther.inFace '' range S.base ∪
    M.toBordismB.toOther.outFace '' range T.base)

/-- The parametrisation of the incoming end is the same in both parts of the library. -/
theorem toOther_inFace (x : S.surface.carrier) :
    M.toBordismB.toOther.inFace x = (BordismB.toOtherDiffeomorph M.toBordismB) (M.toBordismB.inEnd
        x) :=
  congrArg (fun t => (BordismB.toOtherDiffeomorph M.toBordismB) (M.toBordismB.inCollar (t, x)))
      (Subtype.ext (by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [Manifold.halfLineMk]; rfl))

/-- The parametrisation of the outgoing end is the same in both parts of the library. -/
theorem toOther_outFace (x : T.surface.carrier) :
    M.toBordismB.toOther.outFace x = (BordismB.toOtherDiffeomorph M.toBordismB)
        (M.toBordismB.outEnd x) :=
  congrArg (fun t => (BordismB.toOtherDiffeomorph M.toBordismB) (M.toBordismB.outCollar (t, x)))
      (Subtype.ext (by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [Manifold.halfLineMk]; rfl))

/-- The base points correspond. -/
theorem mapsTo_imageCompl (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) '' M.graph.support) :
    MapsTo (M.imageCompl hK) M.otherBasePoints M.graph.basePoints := by
  rintro v (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
  · exact Or.inl ⟨x, hx, by
      show _ = (BordismB.toOtherDiffeomorph M.toBordismB).symm v.1
      rw [← e, M.toOther_inFace, Diffeomorph.symm_apply_apply]⟩
  · exact Or.inr ⟨x, hx, by
      show _ = (BordismB.toOtherDiffeomorph M.toBordismB).symm v.1
      rw [← e, M.toOther_outFace, Diffeomorph.symm_apply_apply]⟩

/-- **The class in the other part of the library**, on the complement of a copy of the graph. -/
def classOther (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) '' M.graph.support) :
    Canon.RelativeCohomologyOne ↥Kᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.otherBasePoints :=
  -Canon.RelativeCohomologyOne.map (M.imageCompl hK) (M.mapsTo_imageCompl hK)
    (relativeCohomology.equivOther (A := (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) _ M.cohomologyClass)

/-- The values of the class on closed curves are minus those of the class. -/
theorem toHomologyHom_classOther (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) ''
    M.graph.support) (γ : C(Circle, ↥Kᶜ)) :
    Canon.RelativeCohomologyOne.toHomologyHom (M.classOther hK) (Canon.loopHomologyClass γ) =
      -relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (FundamentalGroup.circleLoop ((M.imageCompl hK).comp γ)) M.cohomologyClass := by
  rw [classOther, map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
    Canon.singularHomologyMap_loopHomologyClass,
    relativeCohomology.toHomologyHom_equivOther_loopHomologyClass]

/-- **The class restricts to that of the incoming surface.** -/
theorem map_inFace_classOther (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) ''
    M.graph.support)
    (f : C(S.toOther.Punctured, ↥Kᶜ)) (h : MapsTo f S.toOther.baseSet M.otherBasePoints)
    (hf : ∀ x, (f x : M.toBordismB.toOther.carrier) = M.toBordismB.toOther.inFace x) :
    Canon.RelativeCohomologyOne.map f h (M.classOther hK) = S.toOther.omega :=
  relativeCohomology.map_neg_equivOther_of_isPullbackOn M.restrict_in S.markCompl
    S.mapsTo_markCompl (M.imageCompl hK) (M.mapsTo_imageCompl hK) f h fun x => by
      show (BordismB.toOtherDiffeomorph M.toBordismB).symm (f x).1 = _
      rw [hf, M.toOther_inFace, Diffeomorph.symm_apply_apply]
      rfl

/-- **The class restricts to that of the outgoing surface.** -/
theorem map_outFace_classOther (hK : K = (BordismB.toOtherDiffeomorph M.toBordismB) ''
    M.graph.support)
    (f : C(T.toOther.Punctured, ↥Kᶜ)) (h : MapsTo f T.toOther.baseSet M.otherBasePoints)
    (hf : ∀ x, (f x : M.toBordismB.toOther.carrier) = M.toBordismB.toOther.outFace x) :
    Canon.RelativeCohomologyOne.map f h (M.classOther hK) = T.toOther.omega :=
  relativeCohomology.map_neg_equivOther_of_isPullbackOn M.restrict_out T.markCompl
    T.mapsTo_markCompl (M.imageCompl hK) (M.mapsTo_imageCompl hK) f h fun x => by
      show (BordismB.toOtherDiffeomorph M.toBordismB).symm (f x).1 = _
      rw [hf, M.toOther_outFace, Diffeomorph.symm_apply_apply]
      rfl

variable {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
  (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
  M.toBordismB.toOther.carrier}

/-- **The class gives the meridians the degrees of the colours.**  The graph `G` covers the copy
of the graph; its inner points are interior points; and each strand passes an inner point of a
ribbon in the direction of the ribbon and has its colour. -/
theorem weightDegree_classOther_meridian (hG : G.image = (BordismB.toOtherDiffeomorph M.toBordismB)
    '' M.graph.support)
    (hint : ∀ e, ∀ t ∈ interior (G.domain e),
      G.curve e t ∈ (Canon.collarModel 2).interior M.toBordismB.toOther.carrier)
    (hstrand : ∀ e : G.Strand, ∃ (h : M.graph.nhd.Nonempty)
      (ρ : Fin M.graph.diagram.graph.ribbons) (s t : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
        t ∈ interior (G.domain e) ∧ G.curve e t = (BordismB.toOtherDiffeomorph M.toBordismB)
            (M.graph.chart h (M.graph.diagram.strand ρ s)) ∧
        (∃ a : ℝ, 0 < a ∧ G.velocity e t =
          a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) ((BordismB.toOtherDiffeomorph
              M.toBordismB) ∘ M.graph.chart h)
            (M.graph.diagram.strand ρ s)
            (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s)) ∧
        G.strandColour e = Bridge.toOtherObj (M.graph.diagram.colouring.ribbon ρ))
    (e : G.Strand) (γ : C(Circle, ↥G.imageᶜ))
    (hγ : Canon.IsMeridianLoop M.toBordismB.toOther.orientation G.image (G.curve e) (G.domain e)
      γ) :
    Canon.UnrolledWeightModule.weightDegree
      (Canon.RelativeCohomologyOne.toHomologyHom (M.classOther hG) (Canon.loopHomologyClass γ))
      (G.strandColour e) := by
  obtain ⟨h, ρ, s, t₀, hs, ht₀, hcurve, ⟨a, ha, hvel⟩, hcol⟩ := hstrand e
  set ψ : ℝ × ℝ × ℝ → M.toBordismB.toOther.carrier := (BordismB.toOtherDiffeomorph M.toBordismB) ∘
      M.graph.chart h with hψ'
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) ∞ ψ M.graph.nhd :=
    (BordismB.toOtherDiffeomorph M.toBordismB).contMDiff.comp_contMDiffOn
        (M.graph.contMDiffOn_chart h)
  have hinj : InjOn ψ M.graph.nhd := (BordismB.toOtherDiffeomorph
      M.toBordismB).injective.comp_injOn (M.graph.injOn_chart h)
  set o := OverCollarModel.orientation M.toBordismB.carrier M.toBordismB.orientation
  have hpos : ∀ q ∈ M.graph.nhd,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o ψ q :=
    fun q hq => (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      (((M.graph.contMDiffOn_chart h).contMDiffAt
        (M.graph.isOpen_nhd.mem_nhds hq)).mdifferentiableAt
        (by simp))).2 (M.graph.preservesAt_chart h q hq)
  obtain ⟨hpN, u, v, hd, hn⟩ := M.graph.exists_isMeridianDisc_strand ρ hs
  set p := M.graph.diagram.strand ρ s
  have hoff : ∀ q ∈ M.graph.nhd, ψ q ∈ G.image → q ∈ M.graph.diagram.support := fun q hq hm => by
    rw [hG] at hm
    obtain ⟨z, hz, hzq⟩ := hm
    by_contra hq'
    exact M.graph.chart_notMem_support h hq hq' ((BordismB.toOtherDiffeomorph
        M.toBordismB).injective hzq ▸ hz)
  obtain ⟨s', hs', hps', hdisc, hdet'⟩ := id hd
  obtain rfl : s = s' := RibbonGraphB.Diagram.IsMeridianDisc.param_unique hs hs' hps'
  let γ' : C(Circle, ↥G.imageᶜ) :=
    ⟨fun w => ⟨ψ (p + (w : ℂ).re • u + (w : ℂ).im • v), fun hm => by
      have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe w
        rw [Complex.normSq_apply] at this
        linarith [this, sq (w : ℂ).re, sq (w : ℂ).im]
      obtain ⟨h2, h3⟩ := hdisc _ _ h1.le (hoff _ (hn _ _ h1.le) hm)
      exact Circle.coe_ne_zero w (Complex.ext h2 h3)⟩,
    (hψ.continuousOn.comp_continuous (by fun_prop) fun w => hn _ _ (by
      have := Circle.normSq_coe w
      rw [Complex.normSq_apply] at this
      linarith [this, sq (w : ℂ).re, sq (w : ℂ).im])).subtype_mk _⟩
  obtain ⟨μ, hμ, hclass⟩ := G.exists_isMeridianLoop_of_chart (o := o) (γ := γ')
    M.graph.isOpen_nhd hψ hinj hpos ht₀ hpN hcurve ha hvel hdet' hn
    (fun x y hxy hm => hdisc x y hxy (hoff _ (hn x y hxy) hm)) fun w => rfl
  have huniq := G.loopHomologyClass_meridian_eq_of_interior
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 3)) (by simp)) (hint e) hγ hμ
  rw [huniq, ← hclass, hcol, Bridge.weightDegree_toOtherObj, M.toHomologyHom_classOther hG]
  refine M.hasDegree_of_isMeridianDisc h hd hn fun τ => ?_
  show (BordismB.toOtherDiffeomorph M.toBordismB).symm (ψ _) = _
  rw [hψ', Function.comp_apply, Diffeomorph.symm_apply_apply, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **The components that miss the incoming end are admissible.**  The graph `G` covers the copy
of the graph, and every inner point of a ribbon lies on a strand of the same colour. -/
theorem admissible_classOther (hG : G.image = (BordismB.toOtherDiffeomorph M.toBordismB) ''
    M.graph.support)
    (hcover : ∀ (h : M.graph.nhd.Nonempty) (ρ : Fin M.graph.diagram.graph.ribbons),
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ e : G.Strand, ∃ t ∈ G.domain e,
        G.curve e t = (BordismB.toOtherDiffeomorph M.toBordismB) (M.graph.chart h
            (M.graph.diagram.strand ρ s)) ∧
        G.strandColour e = Bridge.toOtherObj (M.graph.diagram.colouring.ribbon ρ))
    (x : M.toBordismB.toOther.carrier)
    (hx : Disjoint (connectedComponent x) M.toBordismB.toOther.inBoundary) :
    (∃ e, Projective (G.strandColour e) ∧ G.curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥G.imageᶜ), (γ 1 : M.toBordismB.toOther.carrier) ∈ connectedComponent x ∧
        ∀ m : ℤ, Canon.RelativeCohomologyOne.toHomologyHom (M.classOther hG)
          (Canon.loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) := by
  have hmap : ∀ y ∈ connectedComponent ((BordismB.toOtherDiffeomorph M.toBordismB).symm x),
      (BordismB.toOtherDiffeomorph M.toBordismB) y ∈ connectedComponent x := fun y hy => by
    have := (BordismB.toOtherDiffeomorph M.toBordismB).continuous.image_connectedComponent_subset
        ((BordismB.toOtherDiffeomorph M.toBordismB).symm x) ⟨y, hy, rfl⟩
    rwa [Diffeomorph.apply_symm_apply] at this
  have hx' : Disjoint (connectedComponent ((BordismB.toOtherDiffeomorph M.toBordismB).symm x))
      (range M.toBordismB.inEnd) := by
    rw [Set.disjoint_left] at hx ⊢
    rintro _ hy ⟨z, rfl⟩
    exact hx (hmap _ hy) ⟨z, M.toOther_inFace z⟩
  rcases M.admissible _ hx' with ⟨y, γ, hy, hγ⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
  · obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
    have hJ : ∀ w, ((BordismB.toOtherDiffeomorph M.toBordismB) (ℓ w : M.toBordismB.carrier)) ∉
        G.image := fun w hw => by
      rw [hG] at hw
      obtain ⟨z, hz, hzw⟩ := hw
      exact (ℓ w).2 ((BordismB.toOtherDiffeomorph M.toBordismB).injective hzw ▸ hz)
    let ℓ' : C(Circle, ↥G.imageᶜ) := ⟨fun w => ⟨_, hJ w⟩,
      ((BordismB.toOtherDiffeomorph M.toBordismB).continuous.comp (continuous_subtype_val.comp
          ℓ.continuous)).subtype_mk _⟩
    refine Or.inr ⟨ℓ', ?_, fun m hm => hγ (-m) ?_⟩
    · show (BordismB.toOtherDiffeomorph M.toBordismB) (ℓ 1 : M.toBordismB.carrier) ∈ _
      rw [show ℓ 1 = y from by simpa using hℓ 0]
      exact hmap _ hy
    · rw [M.toHomologyHom_classOther hG, relativeCohomology.evalLoop_congr _ _ γ fun τ =>
        Subtype.ext (by
          show (BordismB.toOtherDiffeomorph M.toBordismB).symm ((BordismB.toOtherDiffeomorph
              M.toBordismB) (ℓ _ : M.toBordismB.carrier)) = _
          rw [Diffeomorph.symm_apply_apply, hℓ])] at hm
      rw [neg_eq_iff_eq_neg.1 hm, ← QuotientAddGroup.mk_neg]
      simp
  · obtain ⟨e, t, ht, hte, hcol⟩ := hcover h ρ s hs
    refine Or.inl ⟨e, by rw [hcol]; exact (Bridge.projective_toOtherObj_iff _).2 hproj, ?_⟩
    have hpre : _root_.IsPreconnected (G.curve e '' G.domain e) :=
      (show _root_.IsPreconnected (G.domain e) by
        rcases e with i | i
        · exact isPreconnected_univ
        · exact isPreconnected_Icc).image _ (((Bundle.contMDiff_proj (IB := Canon.collarModel 2)
          (TangentSpace (Canon.collarModel 2) :
            M.toBordismB.toOther.carrier → Type _)).comp_contMDiffOn
              (G.contMDiffOn_band e)).continuousOn)
    rw [connectedComponent_eq (hmap _ hmem)]
    exact hpre.subset_connectedComponent ⟨t, ht, hte⟩ ⟨0, by
      rcases e with i | i
      · exact mem_univ _
      · exact ⟨le_rfl, zero_le_one⟩, rfl⟩

end CGP.DecoratedCobordism

end
