/-
The 3-sphere with a ribbon graph and a compatible class as a closed decorated cobordism.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.CGP.TripleDiffeomorphism

/-!
# Closed decorated cobordisms with a prescribed class

A closed ribbon graph drawn in a bordism between two surfaces without points, with a class `ω`
compatible with it in the sense of `CGP.IsCompatible`, which reads the class on the right-hand
meridians of the drawn ribbons, gives a decorated cobordism with the class `-ω`, since decorated
cobordisms read their class on the left-hand ones.  On the 3-sphere the value of `Z` is
`δ ^ n η N`.

## Main results

* `CGP.DecoratedCobordism.ofClosedClass`: the decorated cobordism of a drawing with a compatible
  class.
* `CGP.DecoratedCobordism.isValue_ofClosedClass`: its values of `Z`.
* `CGP.DecoratedCobordism.isValue_ofClosedClass_sphere`: the 3-sphere.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

variable (W : BordismB E.surface E'.surface) [ConnectedSpace W.carrier]
  (P : InManifold.Drawing (WeightModuleB r) W.orientation)

omit [ConnectedSpace W.carrier] in
/-- The graph of a bordism without marked points has no base point. -/
theorem basePoints_ofDrawing_eq_empty :
    (CobordismGraph.ofDrawing (E := E) (E' := E') W P).basePoints = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases hx with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p

/-- The complement of the graph of the bordism, as a subspace of the complement of the graph
drawn by `P`, which has the same points. -/
def openCompl :
    C(↥((CobordismGraph.ofDrawing (E := E) (E' := E') W P).support)ᶜ, ↥(P.graph.support)ᶜ) :=
  ⟨fun y => ⟨y.1, fun hy => y.2 ((CobordismGraph.support_ofDrawing W P).superset hy)⟩,
    continuous_subtype_val.subtype_mk _⟩

variable (w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)

/-- Minus the class `w`, as a class relative to the empty set of base points. -/
def negClass : relativeCohomology ℤ ↥((CobordismGraph.ofDrawing (E := E) (E' := E') W P).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (CobordismGraph.ofDrawing (E := E) (E' := E') W P).basePoints 1 :=
  (relativeCohomology.exists_forget_eq (basePoints_ofDrawing_eq_empty W P) 1
    (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (openCompl W P) w)).choose

omit [ConnectedSpace W.carrier] in
/-- The relative class `negClass` is minus `w` on the complement of the graph. -/
theorem forget_negClass :
    relativeCohomology.forget ℤ _ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (CobordismGraph.ofDrawing (E := E) (E' := E') W P).basePoints 1 (negClass W P w) =
      -singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (openCompl W P) w :=
  (relativeCohomology.exists_forget_eq (basePoints_ofDrawing_eq_empty W P) 1
    (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (openCompl W P) w)).choose_spec

variable (hw : IsCompatible r P.graph w) (hP : ∃ ρ, Projective (P.diagram.colouring.ribbon ρ))
  (n : ℤ)

omit [ConnectedSpace W.carrier] [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- A drawing with a ribbon of projective colour has a chart with a point. -/
theorem nhd_nonempty_of_exists_projective
    (hP : ∃ ρ, Projective (P.diagram.colouring.ribbon ρ)) : P.nhd.Nonempty :=
  ⟨_, P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨hP.choose, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))⟩

/-- The closed decorated cobordism of a drawing in a connected closed bordism with a ribbon of
projective colour, a class `w` compatible with it and the weight `n`: its class is `-w`, read as a
decorated cobordism reads it. -/
def ofClosedClass : DecoratedCobordism E E' where
  toBordismB := W
  graph := CobordismGraph.ofDrawing W P
  cohomologyClass := negClass W P w
  restrict_in := ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
    fun x _ => isEmptyElim x.1, fun x => isEmptyElim x.1,
    (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  restrict_out := ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
    fun x _ => isEmptyElim x.1, fun x => isEmptyElim x.1,
    (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  compatible ρ := by
    obtain ⟨p, u, v, hdisc, hnhd⟩ :=
      P.diagram.exists_isMeridianDisc ρ P.isOpen_nhd P.support_subset_nhd
    obtain ⟨μ, hμe, hμ⟩ := P.exists_isMeridian_of_isMeridianDisc hdisc hnhd
    refine ⟨nhd_nonempty_of_exists_projective W P hP, p, u, v, closedCompl W P (μ 1),
      (FundamentalGroup.circleLoop μ).map (closedCompl W P).continuous, hdisc, hnhd,
      fun t => ?_, ?_⟩
    · refine (hμ (Circle.exp (2 * Real.pi * t))).trans ?_
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
    · have hd := hw _ _ (P.isEdge ρ) μ hμe
      rw [← singularCohomologyB.evalLoop_forget, forget_negClass, map_neg, neg_neg,
        singularCohomologyB.evalLoop_map]
      exact hd
  weight := n
  admissible x _ := by
    obtain ⟨ρ₀, hρ₀⟩ := hP
    exact Or.inr ⟨nhd_nonempty_of_exists_projective W P ⟨ρ₀, hρ₀⟩, ρ₀, 1 / 2,
      ⟨by norm_num, by norm_num⟩,
      by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, hρ₀⟩

/-- A value `v` of `N` on the graph with the class `w` gives the value `δ ^ n η λ ^ b₁ v`. -/
theorem isValue_ofClosedClass (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {v : ℂ}
    (hv : ∀ U : InManifold (WeightModuleB r) (W.orientation.restrictOpens ⊤),
      U = P.graph.mapDiffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞)
        W.orientation.preserves_diffeomorphOpensTop →
      ∀ ι : C(↥(U.support)ᶜ, ↥(P.graph.support)ᶜ), (∀ y, (ι y : W.carrier) = y.1.1) →
        IsTripleValue U (singularCohomologyB.map ℤ _ 1 ι w) v) :
    (ofClosedClass (E := E) (E' := E') W P w hw hP n).IsValue
      ((lambda r * deltaPlus r) ^ n *
        (eta r * lambda r ^ (bettiNumber 1 W.carrier).toNat * v)) := by
  have hne := nhd_nonempty_of_exists_projective W P hP
  set Φ := Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞
  set U := P.graph.mapDiffeomorph Φ W.orientation.preserves_diffeomorphOpensTop with hU
  have hUs : U.support = Φ '' P.graph.support := InManifold.mapDiffeomorph_support _ _ _
  let ι : C(↥(U.support)ᶜ, ↥(P.graph.support)ᶜ) :=
    ⟨fun y => ⟨y.1.1, fun hy => y.2 (hUs.superset ⟨_, hy, rfl⟩)⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hfig : ManifoldFigure.map Subtype.val (ManifoldFigure.map Φ P.graph.figure) =
      P.graph.figure :=
    (ManifoldFigure.map_map _ _ _ (fun z _ => Φ.mdifferentiable (by simp) _)
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans
      (ManifoldFigure.map_id _)
  refine ⟨hr, h4, 1, fun _ => ⊤, fun _ => v, fun _ => isConnected_univ (α := W.carrier),
    fun i i' hii' => absurd (Subsingleton.elim i i') hii', iUnion_const _, fun _ =>
      ⟨W.orientation.restrictOpens ⊤, U, singularCohomologyB.map ℤ _ 1 ι w,
        W.orientation.restrictOpens_preserves ⊤, ?_, ⟨(closedCompl W P).comp ι, fun y => rfl, ?_⟩,
        hv U rfl ι fun y => rfl⟩, ?_⟩
  · refine (ManifoldFigure.IsSame.of_eq hfig).trans ?_
    change ManifoldFigure.IsSame P.graph.figure
      ((CobordismGraph.ofDrawing (E := E) (E' := E') W P).figure.part
        ((⊤ : TopologicalSpace.Opens W.carrier) : Set W.carrier))
    rw [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ]
    exact (CobordismGraph.figure_ofDrawing_isSame W P hne).symm
  · have h0 : (ofClosedClass (E := E) (E' := E') W P w hw hP n).cohomologyClass =
        negClass W P w := rfl
    rw [h0]
    refine (congrArg _ (forget_negClass W P w)).trans ?_
    refine (map_neg _ _).trans (congrArg Neg.neg ?_)
    exact (DFunLike.congr_fun (singularCohomologyB.map_comp ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      1 (openCompl W P) ((closedCompl W P).comp ι)) w).symm
  · rw [pow_one, Fin.prod_univ_one]
    rfl

/-- A surgery value `v` of the graph with the class `w` gives the value `δ ^ n η λ ^ b₁ v`. -/
theorem isValue_ofClosedClass_of_isSurgeryValue (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {v : ℂ}
    (hv : IsSurgeryValue r P.graph w v) :
    (ofClosedClass (E := E) (E' := E') W P w hw hP n).IsValue
      ((lambda r * deltaPlus r) ^ n *
        (eta r * lambda r ^ (bettiNumber 1 W.carrier).toNat * v)) := by
  refine isValue_ofClosedClass W P w hw hP n hr h4 fun U hU ι hι => ?_
  subst hU
  obtain ⟨ℓ', hℓ', hd⟩ := exists_isTripleDiffeomorphism_map
    (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞)
    W.orientation.preserves_diffeomorphOpensTop
    (P.graph.carries_mapDiffeomorph (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) W.carrier ∞)
      W.orientation.preserves_diffeomorphOpensTop)
    (ContinuousMap.id _) w
  have e : ι = ℓ' := ContinuousMap.ext fun y => by
    obtain ⟨hy, he⟩ := hℓ' y
    exact Subtype.ext ((hι y).trans (congrArg Subtype.val he).symm)
  simp only [singularCohomologyB.map_id, LinearMap.id_coe, id_eq] at hd
  rw [e]
  exact Or.inl ((hd.isSurgeryValue_iff _).2 hv)

end CGP.DecoratedCobordism

namespace CGP

variable {r : ℕ} [NeZero r]

set_option maxHeartbeats 1000000 in
-- unifying the carrier of the sphere bordism with the 3-sphere over the half-space is slow
/-- The 3-sphere with the graph drawn by `Λ`, one of whose colours is projective, with a class `w`
compatible with it and the weight `n`: a value `v` of `N` gives the value `δ ^ n η v` of `Z`. -/
theorem DecoratedCobordism.isValue_ofClosedClass_sphere (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    {w : singularCohomologyB ℤ ↥((halfSpaceSphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hw : IsCompatible r (halfSpaceSphereGraph Λ) w)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) {v : ℂ}
    (hv : IsSurgeryValue r (halfSpaceSphereGraph Λ) w v) :
    (DecoratedCobordism.ofClosedClass (E := DecoratedSurface.empty r)
      (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (halfSpaceSphereDrawing Λ) w hw hΛ
        n).IsValue ((lambda r * deltaPlus r) ^ n * (eta r * v)) := by
  have h := DecoratedCobordism.isValue_ofClosedClass_of_isSurgeryValue (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (halfSpaceSphereDrawing Λ) w hw hΛ n
    hr h4 (v := v) hv
  rwa [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one] at h

end CGP

end
