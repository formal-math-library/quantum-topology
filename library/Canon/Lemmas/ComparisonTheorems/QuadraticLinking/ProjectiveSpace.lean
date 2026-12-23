/-
Real projective three-space as the boundary of a 4-manifold with a class of square `-1/2`.
-/
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.BoundaryProducts
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.FlatPair
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.FloerAnalysis.SpinCFour.QuadricForm
import Canon.Lemmas.GaugeAnalysis.QuotientFrame
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.Manifold3.Quadric.Retraction
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Boundary
import Canon.FurtherNotions.ConnectingLift

/-!
# A filling of real projective three-space

The disc bundle `W` of the tangent bundle of the 2-sphere, a part of the complex affine quadric, has
the boundary `ℝP³`.  It is immersed in `ℂ²`, and so it has a complex structure with the first Chern
class zero.  The complex class `y` of `(W, ℝP³)` with the value one on the zero section is integral
on all cycles of `W`, so it lifts the coboundary of a class of `H¹(ℝP³; ℂ/ℤ)`, and `y · y = -1/2`.

## Main definition

* `ComparisonTheorems.QuadraticLinking.projectiveSpace`: real projective three-space, with the orientation
  as the boundary of `W`.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_filling_projectiveSpace`
* `ComparisonTheorems.QuadraticLinking.exists_selfLinking_projectiveSpace`
-/

open AlgebraicTopology FloerAnalysis Manifold3 Set
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- Real projective three-space, oriented as the boundary of the disc bundle of the tangent bundle
of the 2-sphere with its complex orientation. -/
def projectiveSpace : BordismB.ClosedOrientedManifold 3 :=
  { carrier := SphereQuotient Quaternion.signSubgroup, orientation := -projectiveOrientation }

/-- **A filling of real projective three-space** with a complex structure of Chern class zero and a
class of square `-1/2` that lifts the coboundary of a class of `H¹(ℝP³; ℂ/ℤ)`. -/
theorem exists_filling_projectiveSpace :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) projectiveSpace)
      (z : singularChain W.carrier (2 + 2)) (S : AlmostComplexPair W.orientation)
      (τ : SmoothEulerStructure (𝓡 3) projectiveSpace.carrier)
      (u : singularCohomologyB ℤ projectiveSpace.carrier (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
      (y : relativeCocycles ℂ W.carrier ℂ ((𝓡∂ 4).boundary W.carrier) 2),
      Manifold.IsFundamentalCycle W.orientation z ∧
        projectiveSpace.orientation.IsBoundary W.outEnd W.orientation ∧
        RestrictsTo (-projectiveSpace.orientation) W.outEnd S.spinC τ ∧ S.IsChernClass 0 ∧
        FurtherNotions.IsConnectingLift W.outEnd u y ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z = -1 / 2 := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  have hb := W.isBoundary_outEnd_of_empty
  -- the complex structure and its restriction
  have hpres : W.orientation.Preserves Quadric.Space.orientation j :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 ho
  have : SecondCountableTopology Quadric.Space :=
    Quadric.Space.isEmbedding_val.secondCountableTopology
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W.carrier
  obtain ⟨S, hS⟩ := exists_isChernClass_zero_of_atlas_eq Quadric.atlas_eq hpres hinj hj
  obtain ⟨F, -⟩ := GaugeAnalysis.exists_orientedFrame_sphereQuotient Quaternion.signSubgroup
  have hF : IsPositiveFrame (- -projectiveOrientation) (frameMap F) := by
    rw [Manifold.Orientation.neg_neg]
    exact isPositiveFrame_frameMap F
  obtain ⟨A, hA⟩ := FurtherNotions.QuadraticCorrection.exists_isEndFrame hb hF
  have hτ := (hA.restrictsTo_iff ⟨W.contMDiff_outEnd,
    W.contMDiff_outEnd.continuous.isClosedEmbedding hb.2.1.injective, hb.2.2.2.1,
    fun y => hb.2.2.1.subset (mem_range_self y)⟩ S _).2 rfl
  -- the class with the value one on the zero section
  obtain ⟨r, s, hs, ⟨H⟩⟩ := Quadric.exists_homotopy_of_range_eq ⟨j, hj.continuous⟩ hinj hr
  obtain ⟨φ, hφ⟩ := QuadricForm.exists_cocycle_eq_one W j hj hinj hr ho hint hz hs
  have hφS := mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 φ.2).1
  have hφ0 := mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2
  have hsq := QuadricForm.linearCombination_cup_eq_zeroSection W j hj hinj hr ho hint hz hs φ
  -- it is integral on all cycles
  have hφc : ∀ c, singularChainBoundary W.carrier 2 c = 0 →
      ∃ m : ℤ, Finsupp.linearCombination ℤ φ.1 c = m := fun c hc => by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    obtain ⟨m, w, hw⟩ :=
      (Manifold.isFundamentalCycle_sphereTriangulation 2).exists_boundary_eq_sub_zsmul
        (c := singularChainPush 2 r c) (by
          rw [singularChainBoundary_singularChainPush, hc, map_zero])
    have h1 := linearCombination_singularChainPush_eq_of_homotopy H.toContinuousMap (T := univ)
      (fun _ => mem_univ _) (mem_cocyclesOn.2 fun _ _ => congrFun hφ0 _) hc
    rw [show homotopySlice H.toContinuousMap 0 = s.comp r from ContinuousMap.ext H.apply_zero,
      show homotopySlice H.toContinuousMap 1 = .id _ from ContinuousMap.ext H.apply_one,
      show singularChainPush 2 (.id W.carrier) c = c from Finsupp.mapDomain_id] at h1
    have h2 : Finsupp.linearCombination ℤ φ.1
        (singularChainPush 2 s (singularChainBoundary _ 3 w)) = 0 := by
      refine (congrArg _ (singularChainBoundary_singularChainPush 3 s w)).symm.trans ?_
      rw [← linearCombination_singularCoboundary_eq (R := ℚ), hφ0]
      simp
    rw [h1, singularChainPush_comp, eq_add_of_sub_eq hw.symm, map_add, map_add, h2, map_zsmul,
      map_zsmul, zero_add]
    exact ⟨m, (congrArg (m • ·) hφ).trans (zsmul_one m)⟩
  -- so it is a coboundary modulo the integers
  let q := (Rat.castHom ℂ).toAddMonoidHom
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℂ))
  let : DivisibleBy (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ℤ :=
    (QuotientAddGroup.mk'_surjective _).divisibleBy π fun a n => map_zsmul π n a
  obtain ⟨b, -, hbφ⟩ := exists_isVanishingOn_coboundary_eq (R := ℤ) (S := (∅ : Set W.carrier))
    (m := 1) (φ := π.comp q ∘ φ.1) (Module.Baer.of_divisible _) fun c hc => by
      obtain ⟨m, hm⟩ := hφc c (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hc hc)
      refine (linearCombination_comp_addMonoidHom (π.comp q) φ.1 c).trans ?_
      rw [hm]
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp [q]⟩)
  refine ⟨W, z, S, _, Submodule.Quotient.mk ⟨singularCochainMap ℤ _ 1 W.outEnd b,
    mem_singularCocycles_iff.2 ?_⟩, ⟨q ∘ φ.1, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
      mem_singularCocycles_iff.2 ?_⟩, hz, hb, hτ, hS,
    ⟨b, _, rfl, rfl, fun s => congrFun hbφ s⟩, ?_⟩
  · refine (singularCochainMap_singularCoboundary _ _ 1 W.outEnd b).symm.trans ?_
    rw [hbφ]
    exact funext fun σ => (congrArg (π.comp q) (hφS _ fun t =>
      hb.2.2.1.subset ⟨SingularSimplex.toMap σ t, rfl⟩)).trans (map_zero _)
  · exact (congrArg q (hφS σ hσ)).trans (map_zero q)
  · rw [singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ, hφ0]
    exact funext fun _ => map_zero q
  · rw [show cochainCup (LinearMap.mul ℂ ℂ) 2 2 (q ∘ φ.1) (q ∘ φ.1) =
      q ∘ cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1 from funext fun σ => (Rat.cast_mul _ _).symm]
    refine (linearCombination_comp_addMonoidHom q _ z).trans ?_
    rw [hsq, hφ]
    simp [q]

/-- The opposite of a positive frame is positive for the opposite orientation. -/
theorem isPositiveFrame_neg {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {e : ∀ y : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame o e) : IsPositiveFrame (-o) fun y => -e y where
  continuous := (he.continuous.comp (continuous_fst.prodMk continuous_snd.neg)).congr fun p =>
    congrArg (Bundle.TotalSpace.mk p.1) (map_neg (e p.1) p.2)
  bijective y := neg_involutive.bijective.comp (he.bijective y)
  positive y B hB := by
    let C := B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    have h : (C.map (LinearEquiv.neg ℝ)).orientation = o.toFun y :=
      he.positive y (B.map (LinearEquiv.neg ℝ)) fun i => by simp [hB]
    rw [(C.orientation_comp_linearEquiv_eq_neg_iff_det_neg _).2] at h
    · exact (neg_neg C.orientation).symm.trans (congrArg Neg.neg h)
    · rw [show (LinearEquiv.neg ℝ : TangentSpace (𝓡 3) y ≃ₗ[ℝ] _).toLinearMap =
          (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => (neg_one_smul ℝ v).symm,
        LinearMap.det_smul, Module.finrank_eq_card_basis B]
      norm_num

/-- Real projective three-space has a positive frame. -/
theorem exists_isPositiveFrame_projectiveSpace :
    ∃ e, IsPositiveFrame projectiveSpace.orientation e := by
  obtain ⟨F, -⟩ := GaugeAnalysis.exists_orientedFrame_sphereQuotient Quaternion.signSubgroup
  exact ⟨_, isPositiveFrame_neg (isPositiveFrame_frameMap F)⟩

/-- It is connected. -/
theorem connectedSpace_projectiveSpace : ConnectedSpace projectiveSpace.carrier :=
  SphereQuotient.instConnectedSpace _

/-- The same filling with a dual `x` of the class, and the self-linking number `1/2` of `x`: the
complex cochain `v` lifts a cocycle of the class, and `(δv ⌣ v)[μ]` is `1/2` up to an integer. -/
theorem exists_selfLinking_projectiveSpace :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) projectiveSpace)
      (z : singularChain W.carrier (2 + 2)) (S : AlmostComplexPair W.orientation)
      (τ : SmoothEulerStructure (𝓡 3) projectiveSpace.carrier)
      (w : singularCocyclesB ℤ projectiveSpace.carrier (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
      (x : CGP.IsQuadraticLinkingValue.SecondHomology projectiveSpace.carrier
        (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
      (y : relativeCocycles ℂ W.carrier ℂ ((𝓡∂ 4).boundary W.carrier) 2)
      (v : singularCochain projectiveSpace.carrier ℂ 1)
      (μ : singularChain projectiveSpace.carrier 3) (m : ℤ),
      Manifold.IsFundamentalCycle W.orientation z ∧
        projectiveSpace.orientation.IsBoundary W.outEnd W.orientation ∧
        RestrictsTo (-projectiveSpace.orientation) W.outEnd S.spinC τ ∧ S.IsChernClass 0 ∧
        CGP.IsQuadraticLinkingValue.IsPoincareDual projectiveSpace.orientation
          (Submodule.Quotient.mk w) x ∧
        FurtherNotions.IsConnectingLift W.outEnd (Submodule.Quotient.mk w) y ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 y.1 y.1) z = -1 / 2 ∧
        (∀ s, ((v s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s) ∧
        Manifold.IsFundamentalCycle projectiveSpace.orientation μ ∧
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 1
          (singularCoboundary ℂ projectiveSpace.carrier ℂ 1 v) v) μ = m + 1 / 2 := by
  obtain ⟨W, z, S, τ, u, y, hz, hj, hτ, hc, hy, h2⟩ := exists_filling_projectiveSpace
  obtain ⟨x, hx⟩ := CGP.IsQuadraticLinkingValue.exists_isPoincareDual (I := 𝓡 3) (by simp)
    projectiveSpace.orientation u
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace projectiveSpace.orientation
    (n := 3) (by simp)
  have hv : ∀ s, (((w.1 s).out : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = w.1 s := fun s =>
    (w.1 s).out_eq'
  obtain ⟨m, -, hm, -⟩ := exists_products_eq hj hτ.1.1 hz hy hv hμ (c := 0) (map_zero _)
  refine ⟨W, z, S, τ, w, x, y, _, μ, m, hz, hj, hτ, hc, hx, hy, h2, hv, hμ, ?_⟩
  rw [h2] at hm
  linear_combination hm

end ComparisonTheorems.QuadraticLinking

end
