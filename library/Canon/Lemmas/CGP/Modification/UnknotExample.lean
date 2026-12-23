/-
A local modification of an unknot with a projective colour in the 3-sphere.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.Modification.Example
import Canon.Lemmas.CGP.Modification.Splitting
import Canon.Lemmas.CGP.Modification.UnknotClass

/-!
# A local modification of an unknot

In the 3-sphere charted over the half-space let `T` be an unknot coloured by a projective weight
module `P` homogeneous of degree `d`: one closed edge and no coupon, with the compatible class
that takes the value `d` on its meridians.  For every complex number `α` which is not an integer
an arc of the unknot can be replaced by `Γ_α`, giving a local modification.  For `r = 2` the
typical module `V_0` is projective of degree `1`, so the class of the unknot is integral and not
zero.

## Main results

* `CGP.exists_isProjectiveModification_circle`: the local modification, for given morphisms.
* `CGP.exists_isProjectiveModification_unknot`: an unknot of colour `P` has one.
* `CGP.exists_isProjectiveModification_unknot_two`: the example at `r = 2`.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

namespace StandingUnknot

section Figures

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The part of an image of a figure in the image of a set, for an injective map. -/
theorem part_image {r : ℕ} [NeZero r] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {χ : ℝ × ℝ × ℝ → M} (hχ : Function.Injective χ)
    (F : Figure (WeightModuleB r)) (K : Set (ℝ × ℝ × ℝ)) :
    ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) χ F) (χ '' K) =
        Figure.image (𝓡∂ (2 + 1)) χ (figurePart F K) ∧
      ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) χ F) (χ '' K)ᶜ =
        Figure.image (𝓡∂ (2 + 1)) χ (figurePart F Kᶜ) := by
  have key : ∀ (L : Set M) (K' : Set (ℝ × ℝ × ℝ)), (∀ p, χ p ∈ L ↔ p ∈ K') →
      ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) χ F) L =
        Figure.image (𝓡∂ (2 + 1)) χ (figurePart F K') := by
    intro L K' hL
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
        exact ⟨z₀, ⟨hz₀, (hL z₀.1).1 hz⟩, rfl⟩
      · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
        exact ⟨⟨z₀, hz₀, rfl⟩, (hL z₀.1).2 hz⟩
    · ext w
      constructor
      · rintro ⟨⟨w₀, hw₀, h2, hs⟩, x, hx, hxL⟩
        rw [hs.range_eq] at hx
        obtain ⟨q, rfl⟩ := hx
        exact ⟨w₀, ⟨hw₀, w₀.1 q, mem_range_self _, (hL _).1 hxL⟩, h2, hs⟩
      · rintro ⟨w₀, ⟨hw₀, x, ⟨q, rfl⟩, hxK⟩, h2, hs⟩
        refine ⟨⟨w₀, hw₀, h2, hs⟩, χ (w₀.1 q), ?_, (hL _).2 hxK⟩
        rw [hs.range_eq]
        exact ⟨q, rfl⟩
  exact ⟨key _ _ fun p => hχ.mem_set_image, key _ _ fun p => hχ.mem_set_image.not⟩

/-- The figure of a graph drawn in the 3-sphere charted over the half-space. -/
theorem figure_halfSpaceSphereGraph
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (halfSpaceSphereGraph Λ).figure = Figure.image (𝓡∂ (2 + 1)) halfSpaceStereo Λ.figure := by
  show Figure.image (𝓡∂ (2 + 1)) (halfSpaceSphereDrawing Λ).chart Λ.figure = _
  have h : (halfSpaceSphereDrawing Λ).chart = halfSpaceStereo := funext fun p => by
    show Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
      (Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) = _
    rw [show Knot.stereoInv !₂[p.1, p.2.1, p.2.2] = stereoCoords p from
      congrFun stereoInv_coords_eq p]
    rfl
  rw [h]

/-- The points of a graph drawn in the 3-sphere charted over the half-space. -/
theorem support_halfSpaceSphereGraph
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (halfSpaceSphereGraph Λ).support = halfSpaceStereo '' Λ.support := by
  rw [InManifold.support_eq_figure, Diagram.support_eq_figure,
    ← Figure.image_fst_union_iUnion_range (I := 𝓡∂ (2 + 1)), ← figure_halfSpaceSphereGraph]
  rfl

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The modified unknot lies in the union of the circle and of the image of the cube. -/
theorem support_modifiedDiagram_subset :
    (modifiedDiagram f g).support ⊆ circle ∪ tubeImage := by
  rw [Diagram.support_eq_figure, modifiedDiagram_figure_fst, image_union, image_union,
    image_fst_bandFigure, image_fst_bandFigure, image_fst_bandFigure]
  rintro p ((hp | hp | hp) | hp)
  · exact Or.inl hp.1
  · exact Or.inr (tube_line_zero_subset_tubeImage Icc_middle_subset (by simp) hp)
  · exact Or.inr (tube_line_zero_subset_tubeImage Icc_middle_subset (by simp) hp)
  · obtain ⟨_, ⟨c, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hp
    exact Or.inr ⟨_, halfSquare_mem_Icc _ q.2, rfl⟩

end Figures

end StandingUnknot

open StandingUnknot

variable {r : ℕ} [NeZero r]

/-- **A local modification of an unknot.**  Let the unknot drawn by
`CGP.StandingUnknot.circleDiagram P` in the 3-sphere charted over the half-space be coloured by
a projective module `P` homogeneous of degree `d`.  For `α` not an integer, `W` homogeneous of
degree `d - (α + r - 1)` and `f`, `g` with `g ∘ f = Id_P`, the graph with an arc replaced by
`Γ_α` carries a class that makes it a local modification of the unknot with the class that
takes the value `d` on its meridians. -/
theorem exists_isProjectiveModification_circle {P W : WeightModuleB r} {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (hproj : Projective P) (f : P ⟶ typicalModule r α ⊗ W)
    (g : typicalModule r α ⊗ W ⟶ P) (hfg : f ≫ g = 𝟙 P)
    {d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hP : WeightModuleB.hasDegree r d P)
    (hW : WeightModuleB.hasDegree r
      (d - ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W) :
    ∃ (w : singularCohomologyB ℤ ↥((halfSpaceSphereGraph (circleDiagram P)).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (w' : singularCohomologyB ℤ ↥((halfSpaceSphereGraph (modifiedDiagram f g)).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsCompatible r (halfSpaceSphereGraph (circleDiagram P)) w ∧
      (∀ e μ, (halfSpaceSphereGraph (circleDiagram P)).IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w = d) ∧
      (∀ (y : ↥((halfSpaceSphereGraph (circleDiagram P)).support)ᶜ) (γ : Path y y),
        ∃ k : ℤ,
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = k • d) ∧
      IsProjectiveModification (halfSpaceSphereGraph (circleDiagram P)) w
        (halfSpaceSphereGraph (modifiedDiagram f g)) w' := by
  set a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) with ha
  have hab : a + (d - a) = d := add_sub_cancel a d
  have hψ := preserves_diffeomorph_overHalfSpace_sphere
  have hcarries : ∀ Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty,
      (sphereGraph Λ).Carries
        (Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
        (halfSpaceSphereGraph Λ) := fun Λ => by
    rw [halfSpaceSphereGraph_eq]
    exact InManifold.carries_mapDiffeomorph _ _ hψ
  obtain ⟨ℓ, hℓ, htriple⟩ := exists_isTripleDiffeomorphism_map _ hψ (hcarries (circleDiagram P))
    (circleMap P) (torusPairClass a (d - a))
  obtain ⟨ℓ', hℓ', htriple'⟩ := exists_isTripleDiffeomorphism_map _ hψ
    (hcarries (modifiedDiagram f g)) (modifiedMap f g) (torusPairClass a (d - a))
  have hmer : ∀ e μ, (halfSpaceSphereGraph (circleDiagram P)).IsMeridian e μ →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ)
        (singularCohomologyB.map ℤ _ 1 ℓ (torusPairClass a (d - a))) = d := by
    intro e μ hμ
    obtain ⟨μ₀, hμ₀, hμ₀f⟩ := htriple.exists_comp_eq μ
    rw [htriple.evalLoop_eq μ₀ μ hμ₀f,
      evalLoop_circle_of_isMeridian a (d - a) P (htriple.symm.isMeridian hμ μ₀ hμ₀), hab]
  refine ⟨singularCohomologyB.map ℤ _ 1 ℓ (torusPairClass a (d - a)),
    singularCohomologyB.map ℤ _ 1 ℓ' (torusPairClass a (d - a)), ?_, hmer, ?_, ?_⟩
  · -- compatibility of the class of the unknot
    intro e X he μ hμ
    rw [hmer e μ hμ]
    obtain ⟨ρ, hρ⟩ :=
      InManifold.IsEdge.exists_ribbon (P := halfSpaceSphereDrawing (circleDiagram P)) he
    rw [← hρ]
    exact hP
  · -- the values on closed curves are multiples of `d`
    intro y γ
    obtain ⟨hy, -⟩ := hℓ y
    have hsplit : ℓ = ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp ℓ).prodMk
        ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp ℓ) := by
      ext1 x
      obtain ⟨hx, he⟩ := hℓ x
      show ℓ x = ((ℓ x).1, (ℓ x).1)
      rw [he]
      rfl
    rw [hsplit, evalLoop_map_torusPairClass, ← zsmul_add, hab]
    exact ⟨_, rfl⟩
  -- the modification
  have hinj : Function.Injective halfSpaceStereo := injective_halfSpaceStereo
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ halfSpaceStereo :=
    isOrientedCube_halfSpaceStereo.1
  have himg : (halfSpaceStereo ∘ tube) '' Icc 0 1 = halfSpaceStereo '' tubeImage :=
    image_comp _ _ _
  have hmap : ∀ F : Figure (WeightModuleB r),
      Figure.image (𝓡∂ (2 + 1)) halfSpaceStereo (F.map tube) =
        Figure.image (𝓡∂ (2 + 1)) (halfSpaceStereo ∘ tube) F := fun F =>
    Figure.image_map (fun p => (hsm p).mdifferentiableAt (by simp))
      (contDiff_tube.differentiable (by simp)) F
  have hT := part_image hinj (circleDiagram P).figure tubeImage
  have hT' := part_image hinj (modifiedDiagram f g).figure tubeImage
  refine ⟨P, W, α, f, g, tubeDom, halfSpaceStereo ∘ tube, hproj, hα, hfg, isOpen_tubeDom, ?_, ?_,
    hinj.comp_injOn injOn_tube, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cube_eq_Icc]
    exact Icc_subset_tubeDom
  · exact (hsm.comp contDiff_tube.contMDiff).contMDiffOn
  · intro p hp
    exact Manifold.Orientation.PreservesAt.comp (isOrientedCube_halfSpaceStereo.2.1 (tube p))
      (preservesAt_tube hp) ((hsm _).mdifferentiableAt (by simp))
      ((contDiff_tube.contMDiff p).mdifferentiableAt (by simp))
  · rw [cube_eq_Icc, himg, figure_halfSpaceSphereGraph, hT.1, (circleDiagram_part P).1]
    exact hmap _
  · rw [cube_eq_Icc, himg, figure_halfSpaceSphereGraph, hT'.1, (modifiedDiagram_part f g).1]
    exact hmap _
  · rw [cube_eq_Icc, himg, figure_halfSpaceSphereGraph, figure_halfSpaceSphereGraph, hT.2, hT'.2,
      (circleDiagram_part P).2, (modifiedDiagram_part f g).2]
  · rw [cube_eq_Icc, himg]
    have hsub : (halfSpaceSphereGraph (modifiedDiagram f g)).support ⊆
        (halfSpaceSphereGraph (circleDiagram P)).support ∪ halfSpaceStereo '' tubeImage := by
      rw [support_halfSpaceSphereGraph, support_halfSpaceSphereGraph, circleDiagram_support,
        ← image_union]
      exact image_mono (support_modifiedDiagram_subset f g)
    refine ⟨⟨fun y => ⟨y.1, fun h => y.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨fun y => ⟨y.1, fun h => y.2 (hsub h)⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ => rfl, fun _ => rfl, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    congr 2
    refine ContinuousMap.ext fun y => ?_
    set x := (Manifold.OverHalfSpace.diffeomorph 3
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm y.1 with hx
    have hout : x ∉ stereoCoords '' tubeImage := by
      rintro ⟨p, hp, hpx⟩
      refine y.2 (Or.inr ⟨p, hp, ?_⟩)
      rw [halfSpaceStereo, hpx, hx, Diffeomorph.apply_symm_apply]
    obtain ⟨h₁, e₁⟩ := hℓ ⟨y.1, fun h => y.2 (Or.inl h)⟩
    obtain ⟨h₂, e₂⟩ := hℓ' ⟨y.1, fun h => y.2 (hsub h)⟩
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    exact Prod.ext
      (Circle.unitVector_congr (sphereFunction_eq_of_notMem hout (-1)).symm
        (fun h => h₁ (zeros_circle P _ h)) fun h => h₂ (zeros_modified f g (Or.inl rfl) _ h))
      (Circle.unitVector_congr (sphereFunction_eq_of_notMem hout 1).symm
        (fun h => h₁ (zeros_circle P _ h)) fun h => h₂ (zeros_modified f g (Or.inr rfl) _ h))
  · refine htriple'.isCompatible_iff.2 ?_
    intro e X he μ hμ
    rcases evalLoop_modified_of_isMeridian f g a (d - a) he hμ with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h, hab]
      exact hP
    · rw [h]
      exact (hasDegree_typicalModule_iff r α _).2 rfl
    · rw [h]
      exact hW

/-- **An unknot with a projective colour has local modifications.**  For a projective weight
module `P` homogeneous of degree `d` and a complex number `α` which is not an integer, there is
in the 3-sphere charted over the half-space an unknot `T` coloured `P` - its points are the
image of a round circle of space, it has no coupon, and it has one edge, of colour `P` - with a
compatible class whose value on its meridians is `d` and on closed curves a multiple of `d`,
which has a local modification along its edge. -/
theorem exists_isProjectiveModification_unknot {P : WeightModuleB r} (hproj : Projective P)
    {d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hP : WeightModuleB.hasDegree r d P) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) :
    ∃ (T : InManifold (WeightModuleB r)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (T' : InManifold (WeightModuleB r)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.coupons = ∅ ∧ T.support = halfSpaceStereo '' StandingUnknot.circle ∧
      (∀ e X, T.IsEdge e X ↔ e = T.support ∧ X = P) ∧
      IsCompatible r T w ∧
      (∀ e μ, T.IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w = d) ∧
      (∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ k : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w = k • d) ∧
      IsProjectiveModification T w T' w' := by
  obtain ⟨W, f, g, hfg, hW⟩ := WeightModuleB.exists_splitting_typicalModule α hproj hP
  obtain ⟨w, w', h1, h2, h3, h4⟩ :=
    exists_isProjectiveModification_circle hα hproj f g hfg hP hW
  have hsupp : (halfSpaceSphereGraph (circleDiagram P)).support =
      halfSpaceStereo '' StandingUnknot.circle := by
    rw [support_halfSpaceSphereGraph, circleDiagram_support]
  refine ⟨_, w, _, w', ?_, hsupp, ?_, h1, h2, h3, h4⟩
  · show (halfSpaceSphereGraph (circleDiagram P)).figure.2 = ∅
    rw [figure_halfSpaceSphereGraph, circleDiagram_figure]
    simp [Figure.image]
  · intro e X
    have hedge : (halfSpaceSphereDrawing (circleDiagram P)).edge (0 : Fin 1) =
        (halfSpaceSphereGraph (circleDiagram P)).support := by
      show _ = (halfSpaceSphereDrawing (circleDiagram P)).graph.support
      rw [InManifold.Drawing.support_graph]
      show _ '' (circleStrand '' Icc 0 1) = _ '' (circleDiagram P).support
      rw [image_circleStrand, circleDiagram_support]
    refine (halfSpaceSphereDrawing (circleDiagram P)).isEdge_iff.trans ⟨?_, ?_⟩
    · rintro ⟨ρ, rfl, rfl⟩
      obtain rfl : ρ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨hedge, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(0 : Fin 1), hedge, rfl⟩

/-- **The example at `r = 2`.**  The typical module `V_0` is projective of degree `1`; the
unknot it colours has an integral class with the value `1`, which is not zero, on the meridians,
and a local modification with any `α` which is not an integer. -/
theorem exists_isProjectiveModification_unknot_two {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ∃ (T : InManifold (WeightModuleB 2)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (T' : InManifold (WeightModuleB 2)
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)))
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      T.coupons = ∅ ∧ T.support = halfSpaceStereo '' StandingUnknot.circle ∧
      (∀ e X, T.IsEdge e X ↔ e = T.support ∧ X = typicalModule 2 0) ∧
      IsCompatible 2 T w ∧
      (∀ e μ, T.IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w =
            ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      (∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ k : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
          ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      IsProjectiveModification T w T' w' := by
  have hd : WeightModuleB.hasDegree 2 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (typicalModule 2 0) :=
    (hasDegree_typicalModule_iff 2 0 _).2 (by norm_num)
  obtain ⟨T, w, T', w', h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_isProjectiveModification_unknot
      (WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)) hd hα
  refine ⟨T, w, T', w', h1, h2, h3, h4, h5, fun y γ => ?_, h7⟩
  obtain ⟨k, hk⟩ := h6 y γ
  refine ⟨k, hk.trans ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, zsmul_one]

end CGP
