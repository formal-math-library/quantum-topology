/-
The holonomy of circle connections on the three-torus, as a field on a manifold with boundary.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.TrivialisedThreeFields
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Manifold.FundamentalCyclePushDense
import Canon.Manifold.Orientation.ModelChange

/-!
# A closed circle field with holonomy `i`

The connection of the rotating potential on the three-torus, charted over the half-space, is a
closed field. For every universal data of the circle at the square of the winding cocycle its
holonomy is `exp (2πi c² / (2π))`, which is also the action of its sections; for the amplitude
`√(π / 2)` it is `i`, which is neither one nor its conjugate.

## Main definitions

* `ChernSimons.CircleAction.torusField`: the field.

## Main results

* `ChernSimons.CircleAction.isHolonomy_torusField_iff`: its holonomy.
* `ChernSimons.CircleAction.isSectionAction_torusField_iff`: the action of its sections.
* `ChernSimons.CircleAction.exists_closedField_holonomy_I`: a field with holonomy `i`.
-/

open Bundle MulOpposite Set Manifold AlgebraicTopology
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.CircleAction

attribute [local instance] PrincipalBundle.rightMulAction

/-- The model of the total space over the half-space. -/
abbrev halfSpaceModel := ModelWithCorners.prod (𝓡∂ 3) (𝓡 1)

/-- The three-torus charted over the half-space. -/
abbrev HalfSpaceTorus := OverHalfSpace 3 (FlatTorus 3)

/-- The identity of the three-torus. -/
abbrev chartChange := OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞

instance : CompactSpace HalfSpaceTorus := (chartChange).toHomeomorph.compactSpace

instance : T2Space HalfSpaceTorus := (chartChange).toHomeomorph.t2Space

/-- The bundle map back to the torus with its own charts. -/
def toFlat (p : (product Circle HalfSpaceTorus).E) : (product Circle (FlatTorus 3)).E :=
  ((chartChange).symm p.1, p.2)

/-- The bundle map from the torus with its own charts. -/
def ofFlat (p : (product Circle (FlatTorus 3)).E) : (product Circle HalfSpaceTorus).E :=
  (chartChange p.1, p.2)

/-- The map back is smooth. -/
theorem contMDiff_toFlat : ContMDiff halfSpaceModel ((𝓡 3).prod (𝓡 1)) ∞ toFlat :=
  ((chartChange).symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The map from the torus is smooth. -/
theorem contMDiff_ofFlat : ContMDiff ((𝓡 3).prod (𝓡 1)) halfSpaceModel ∞ ofFlat :=
  ((chartChange).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The two maps are inverse. -/
theorem toFlat_ofFlat (p : (product Circle (FlatTorus 3)).E) : toFlat (ofFlat p) = p :=
  Prod.ext ((chartChange).symm_apply_apply p.1) rfl

/-- The connection of amplitude `c` over the half-space. -/
def halfSpaceConnection (c : ℝ) (p : (product Circle HalfSpaceTorus).E) :
    TangentSpace halfSpaceModel p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  torusConnection c (toFlat p) ∘L mfderiv halfSpaceModel ((𝓡 3).prod (𝓡 1)) toFlat p

/-- It is a connection. -/
theorem isConnection_halfSpaceConnection (c : ℝ) :
    (product Circle HalfSpaceTorus).IsConnection (𝓡 1) halfSpaceModel
      (isSmooth_product (𝓡 1) Circle (𝓡∂ 3)) (halfSpaceConnection c) :=
  PrincipalBundle.isConnection_comp_mfderiv (isSmooth_product (𝓡 1) Circle (𝓡∂ 3))
    contMDiff_toFlat (fun _ _ => rfl) (isConnection_torusConnection c)

/-- The map from the torus pulls it back to the connection of amplitude `c`. -/
theorem ofFlat_mem_connectionMaps (c : ℝ) :
    ofFlat ∈ PrincipalBundle.connectionMaps (halfSpaceConnection c) (torusConnection c) :=
  ⟨contMDiff_ofFlat, fun _ _ => rfl, fun q =>
    PrincipalBundle.comp_mfderiv_inverse (contMDiff_toFlat.mdifferentiable (by simp))
      (contMDiff_ofFlat.mdifferentiable (by simp)) toFlat_ofFlat (torusConnection c) q⟩

/-- The field on the closed three-torus of the connection of amplitude `c`. -/
@[reducible] def torusField (c : ℝ) : ThreeManifoldField (𝓡 1) Circle where
  carrier := HalfSpaceTorus
  orientation := OverHalfSpace.orientation 3 (FlatTorus.orientation 3)
  EP := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)
  HP := ModelProd (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 1))
  IP := halfSpaceModel
  bundle := product Circle HalfSpaceTorus
  isSmooth := isSmooth_product (𝓡 1) Circle (𝓡∂ 3)
  connection := halfSpaceConnection c
  isConnection := isConnection_halfSpaceConnection c
  boundary := TrivialisedFields.surface (𝓡 1) (BordismB.ClosedOrientedManifold.empty 2)
    (contMDiff_const (c := (1 : Circle)))
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    (range_eq_empty _).trans ModelWithCorners.Boundaryless.boundary_eq_empty.symm,
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  restriction q := isEmptyElim q.1
  mem_connectionMaps := ⟨fun q => isEmptyElim q.1, fun _ q => isEmptyElim q.1,
    fun q => isEmptyElim q.1⟩
  proj_restriction q := isEmptyElim q.1

instance (c : ℝ) : IsEmpty (torusField c).boundary.surface.carrier :=
  ⟨fun x => isEmptyElim x⟩

/-- The image of a fundamental cycle of the torus in its own charts. -/
theorem exists_cycle_ofFlat (x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3) :
    ∃ y : SmoothFundamentalCycle (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) 3,
      y.chain = pushChain (chartChange).contMDiff 3 x.chain := by
  have : LocallyConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyConnectedSpace HalfSpaceTorus :=
    (chartChange).toHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  refine ⟨⟨_, ?_⟩, rfl⟩
  rw [toSingularChain_pushChain]
  refine IsFundamentalCycle.push_of_dense finrank_euclideanSpace_fin x.isFundamentalCycle _ ?_
    (S := univ) (fun y _ => subset_closure (mem_univ y)) fun y _ _ => ?_
  · rw [singularChainBoundary_singularChainPush,
      x.isFundamentalCycle.boundary_eq_zero, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨z, rfl⟩ := (chartChange).surjective y
    exact ⟨z, rfl, BoundarylessManifold.isInteriorPoint,
      (chartChange).mdifferentiable (by simp) z,
      ModelChange.preserves_equiv _ _ _ z, fun z' h => (chartChange).injective h⟩

/-- The image of a fundamental cycle over the half-space in the torus. -/
theorem exists_cycle_toFlat
    (x : SmoothFundamentalCycle (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) 3) :
    ∃ y : SmoothFundamentalCycle (FlatTorus.orientation 3) 3,
      y.chain = pushChain (chartChange).symm.contMDiff 3 x.chain := by
  have : LocallyConnectedSpace (FlatTorus 3) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  refine ⟨⟨_, ?_⟩, rfl⟩
  rw [toSingularChain_pushChain]
  refine IsFundamentalCycle.push_of_dense finrank_euclideanSpace_fin x.isFundamentalCycle _ ?_
    (S := univ) (fun y _ => subset_closure (mem_univ y)) fun y _ _ => ?_
  · rw [singularChainBoundary_singularChainPush,
      x.isFundamentalCycle.boundary_eq_zero, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨z, rfl⟩ := (chartChange).symm.surjective y
    exact ⟨z, rfl, BoundarylessManifold.isInteriorPoint,
      (chartChange).symm.mdifferentiable (by simp) z,
      ModelChange.preserves_equiv_symm _ _ _ z, fun z' h => (chartChange).symm.injective h⟩

variable {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam) (hD : D.form = CircleLevel.levelForm)

include hD in
/-- The value of the cochain on the field. -/
theorem cochain_torusField (c : ℝ)
    (F : PrincipalBundle.connectionMaps D.connection (halfSpaceConnection c)) {f : HalfSpaceTorus → D.B}
    (hf : ContMDiff (𝓡∂ 3) D.IB ∞ f)
    (hfF : ∀ p, f ((product Circle HalfSpaceTorus).proj p) = D.bundle.proj (F.1 p))
    (x : SmoothFundamentalCycle (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) 3) :
    (D.cochain (pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) =
      ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨y, hy⟩ := exists_cycle_toFlat x
  have h := (isClosedActionValue_torusConnection D hD c).2.2
    ⟨F.1 ∘ ofFlat, PrincipalBundle.comp_mem_connectionMaps F.2 (ofFlat_mem_connectionMaps c)⟩ y
    (f ∘ chartChange) (hf.comp (chartChange).contMDiff) fun p => hfF (ofFlat p)
  rw [hy, pushChain_pushChain] at h
  rw [← h, pushChain_congr hf (((hf.comp (chartChange).contMDiff)).comp
    (chartChange).symm.contMDiff) fun t => congrArg f ((chartChange).apply_symm_apply t).symm]

/-- The field has a classifying map with a map of bases, and a fundamental cycle that is a
cycle. -/
theorem exists_torusField_data (c : ℝ) :
    ∃ (F : PrincipalBundle.connectionMaps D.connection (halfSpaceConnection c))
      (f : HalfSpaceTorus → D.B) (_ : ContMDiff (𝓡∂ 3) D.IB ∞ f)
      (_ : ∀ p, f ((product Circle HalfSpaceTorus).proj p) = D.bundle.proj (F.1 p))
      (x : SmoothFundamentalCycle (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) 3)
      (u : ((smoothSingularChainComplex (𝓡∂ 3) HalfSpaceTorus).cycles 3 : ModuleCat.{0} ℤ)),
      ((smoothSingularChainComplex (𝓡∂ 3) HalfSpaceTorus).iCycles 3).hom u = x.chain := by
  obtain ⟨F⟩ :=
    (D.connectionMaps_nonempty_threeManifold (isConnection_halfSpaceConnection c)).to_subtype
  obtain ⟨f, hf, hfF⟩ :=
    D.exists_baseMap_threeManifold (isSmooth_product (𝓡 1) Circle (𝓡∂ 3)) F
  obtain ⟨x, -⟩ :=
    exists_cycle_ofFlat ⟨_, ThreeLattice.isFundamentalCycle_sweepCycle⟩
  exact ⟨F, f, hf, hfF, x, smoothSingularChainComplex.exists_iCycles_eq_succ (𝓡∂ 3) HalfSpaceTorus 2
    x.chain x.chainBoundary_eq_zero⟩

include hD in
/-- **The holonomy of the field.** For every universal data at the level it is
`exp (2πi c² / (2π))` and nothing else. -/
theorem isHolonomy_torusField_iff (c : ℝ) (z : Circle) :
    IsHolonomy D (torusField c) z ↔
      z = AddCircle.toCircle ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨fun h => ?_, fun h =>
    ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, fun F f hf hfF x u hu => ?_⟩⟩
  · obtain ⟨F, f, hf, hfF, x, u, hu⟩ := exists_torusField_data D c
    rw [h.2 F f hf hfF x u hu, ← cochain_torusField D hD c F hf hfF x, ← hu]
    rfl
  · rw [h, ← cochain_torusField D hD c F hf hfF x, ← hu]
    rfl

include hD in
/-- **The action of the sections of the field.** It is the same number, and nothing else. -/
theorem isSectionAction_torusField_iff (c : ℝ) (z : Circle) :
    IsSectionAction D (torusField c) z ↔
      z = AddCircle.toCircle ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨F, f, hf, hfF, x₀, -, -⟩ := exists_torusField_data D c
  have : SecondCountableTopology HalfSpaceTorus := (chartChange).toHomeomorph.symm.secondCountableTopology
  have key : ∀ (σ : HalfSpaceTorus → (product Circle HalfSpaceTorus).E), ContMDiff (𝓡∂ 3) halfSpaceModel ∞ σ →
      (∀ p, (product Circle HalfSpaceTorus).proj (σ p) = p) →
      ∀ x : SmoothFundamentalCycle (OverHalfSpace.orientation 3 (FlatTorus.orientation 3)) 3,
        ((chainIntegral (𝓡∂ 3) (Manifold.pullback (𝓡∂ 3) halfSpaceModel σ
          (PrincipalBundle.chernSimonsForm (𝓡 1) halfSpaceModel (product Circle HalfSpaceTorus) (k := 1) D.form
            ⟨halfSpaceConnection c, isConnection_halfSpaceConnection c⟩)) x.chain : ℝ) :
          AddCircle (1 : ℝ)) = ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
    intro σ hσ hσp x
    rw [← D.cochain_pushChain_eq_chernSimonsForm (isConnection_halfSpaceConnection c)
      finrank_euclideanSpace_fin.le F hf hfF hσ hσp x.chainBoundary_eq_zero,
      cochain_torusField D hD c F hf hfF x]
  have hσ₁ : ContMDiff (𝓡∂ 3) halfSpaceModel ∞
      fun m : HalfSpaceTorus => ((m, 1) : (product Circle HalfSpaceTorus).E) :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨fun h => ?_, fun h => ⟨?_, ⟨_, hσ₁, fun _ => rfl⟩, ⟨x₀⟩, fun σ hσ hσp x => ?_⟩⟩
  · exact (h.2.2.2 _ hσ₁ (fun _ => rfl) x₀).trans (congrArg _ (key _ hσ₁ (fun _ => rfl) x₀))
  · exact ModelWithCorners.Boundaryless.boundary_eq_empty
  · exact h.trans (congrArg _ (key σ hσ hσp x).symm)

/-- **A closed field with holonomy `i`.** A closed field on the three-torus has, for every
universal data at the level, the holonomy `exp (2πi / 4)` and no other, and the same action of
sections; this number is neither one nor its conjugate. -/
theorem exists_closedField_holonomy_I (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
    (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    ∃ (W : ThreeManifoldField (𝓡 1) Circle) (z : Circle), (z : ℂ) = Complex.I ∧ z ≠ 1 ∧
      z ≠ z⁻¹ ∧ (∀ z', IsHolonomy D W z' ↔ z' = z) ∧ ∀ z', IsSectionAction D W z' ↔ z' = z := by
  refine ⟨torusField (Real.sqrt (π / 2)), Circle.exp (π / 2), ?_⟩
  have hc : AddCircle.toCircle ((Real.sqrt (π / 2) ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) =
      Circle.exp (π / 2) := by
    rw [Real.sq_sqrt (by positivity), AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  have hI : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  refine ⟨hI, fun h => ?_, fun h => ?_, fun z' => ?_, fun z' => ?_⟩
  · have := congrArg Subtype.val h
    simp [hI, Complex.ext_iff] at this
  · have := congrArg Subtype.val h
    simp [hI, Complex.ext_iff] at this
    norm_num at this
  · rw [isHolonomy_torusField_iff D (form_eq_levelForm D), hc]
  · rw [isSectionAction_torusField_iff D (form_eq_levelForm D), hc]

end ChernSimons.CircleAction

end
