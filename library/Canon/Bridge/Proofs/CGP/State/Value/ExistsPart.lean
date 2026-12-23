/-
The triples of the clopen connected parts of a decorated cobordism without ends.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Compatible
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.Bridge.Proofs.CGP.State.Cobordism.StrandMeridian
import Canon.Bridge.Proofs.CGP.State.ValueClosed
import Canon.Lemmas.CGP.GraphMeridian
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# The triple of a part of a closed decorated cobordism

A clopen connected part of a decorated cobordism between surfaces without points carries the
drawing of the pieces of the graph in it and minus the restriction of the class. This triple is
compatible, and the admissibility of the cobordism gives it a closed curve on which the class is
not integral or a ribbon with a projective colour.

## Main results

* `CGP.DecoratedCobordism.exists_partInclusion`
* `CGP.DecoratedCobordism.isCompatible_part`
* `CGP.DecoratedCobordism.exists_loop_or_projective`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology.singularCohomologyB

/-- A class which is integral on closed curves is integral on loops. -/
theorem exists_int_eq_evalLoop_of_circle {Y : Type*} [TopologicalSpace Y]
    {w : singularCohomologyB ℤ Y (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : ∀ γ : C(Circle, Y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w = ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (y : Y) (γ : Path y y) : ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  obtain rfl : ℓ 1 = y := by simpa using hℓ 0
  rw [show γ = FundamentalGroup.circleLoop ℓ from Path.ext (funext fun t => (hℓ t).symm)]
  exact h ℓ

end AlgebraicTopology.singularCohomologyB

namespace CGP.DecoratedCobordism

open AlgebraicTopology QuantumGroup UnrolledSl2 BordismB RibbonGraphB

variable {r : ℕ} [NeZero r] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier] (X : DecoratedCobordism E E') [Nonempty X.toBordismB.carrier]
  (U : Opens X.toBordismB.carrier) (hU : IsClosed (U : Set X.toBordismB.carrier)) [Nonempty U]

/-- The complement of the part of the graph goes into the complement of the graph. -/
theorem exists_partInclusion :
    ∃ ι : C(↥((X.graph.partDrawing U hU).graph.support)ᶜ, ↥(X.graph.support)ᶜ),
      ∀ y, (ι y : X.toBordismB.carrier) = ((y : U) : X.toBordismB.carrier) :=
  have h : ∀ y : ↥((X.graph.partDrawing U hU).graph.support)ᶜ,
      ((y : U) : X.toBordismB.carrier) ∈ (X.graph.support)ᶜ := fun y hy =>
    y.2 ((X.graph.support_partDrawing U hU).superset hy)
  ⟨⟨fun y => ⟨((y : U) : X.toBordismB.carrier), h y⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩

variable {ι : C(↥((X.graph.partDrawing U hU).graph.support)ᶜ, ↥(X.graph.support)ᶜ)}
  (hι : ∀ y, (ι y : X.toBordismB.carrier) = ((y : U) : X.toBordismB.carrier))

  {w : singularCohomologyB ℤ ↥((X.graph.partDrawing U hU).graph.support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  (hw : singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
    (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      X.graph.basePoints 1 X.cohomologyClass) = -w)

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] [Nonempty X.toBordismB.carrier] in
/-- The value of minus the class pulled to a space over the complement. -/
theorem evalLoop_neg_map {Y : Type} [TopologicalSpace Y] (k : C(Y, ↥(X.graph.support)ᶜ))
    (μ : C(Circle, Y)) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ)
        (-(singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k
          (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            X.graph.basePoints 1 X.cohomologyClass))) =
      -relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        ((FundamentalGroup.circleLoop μ).map k.continuous) X.cohomologyClass := by
  rw [map_neg, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_forget]

include hι hw in
/-- **The triple of a part is compatible.** -/
theorem isCompatible_part {C : BordismB.ClosedOrientedManifold 3}
    (f : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ C.carrier)
    (hf : (X.toBordismB.orientation.restrictOpens U).Preserves C.orientation f) :
    IsCompatible r (X.graph.partDrawing U hU).graph w := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_isTripleDiffeomorphism_map f hf
    ((InManifold.carries_mapDiffeomorph (X.graph.partDrawing U hU).graph f hf))
    (ContinuousMap.id ↥((X.graph.partDrawing U hU).graph.support)ᶜ) w
  rw [singularCohomologyB.map_id, LinearMap.id_apply] at hℓ
  refine hℓ.isCompatible_iff.1 ?_
  obtain rfl : w = -(singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
      (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        X.graph.basePoints 1 X.cohomologyClass)) := by rw [hw, neg_neg]
  generalize singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ℓ _ = w' at hℓ ⊢
  clear ℓ
  revert w'
  rw [← InManifold.Drawing.mapDiffeomorph_graph]
  intro w' hℓ
  refine isCompatible_graph_of_discs _ fun ρ => ?_
  have hK := X.graph.separates_preimage U hU
  let ρ₀ : Fin X.graph.diagram.graph.ribbons :=
    (X.graph.diagram.graph.keptRibbon (X.graph.diagram.ribbonsOutside (X.graph.totalChart ⁻¹' U)) ρ).1
  have hρ₀ : X.graph.diagram.strand ρ₀ 0 ∈ X.graph.totalChart ⁻¹' U := Diagram.notMem_ribbonsOutside.1
    (X.graph.diagram.graph.keptRibbon (X.graph.diagram.ribbonsOutside (X.graph.totalChart ⁻¹' U)) ρ).2
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hp, u, v, hd, hn⟩ := X.graph.exists_isMeridianDisc_strand ρ₀ hhalf
  have hne : X.graph.nhd.Nonempty := ⟨_, hp⟩
  let p := X.graph.diagram.strand ρ₀ (1 / 2)
  -- the disc lies in the part
  let Dd : Set (ℝ × ℝ × ℝ) :=
    (fun z : ℂ => p + z.re • u + z.im • v) '' Metric.closedBall (0 : ℂ) 1
  have hmemD : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ Dd := fun x y hxy =>
    ⟨⟨x, y⟩, by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk]
      linarith, rfl⟩
  have hDn : Dd ⊆ X.graph.nhd := by
    rintro _ ⟨z, hz, rfl⟩
    refine hn _ _ ?_
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at hz
    linarith
  have hDU : X.graph.totalChart '' Dd ⊆ U :=
    (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (by fun_prop)).image _
      (X.graph.contMDiffOn_totalChart.continuousOn.mono hDn)).subset_isClopen ⟨hU, U.isOpen⟩
      ⟨_, mem_image_of_mem _ (hmemD 0 0 (by norm_num)), by
        simp only [zero_smul, add_zero]
        exact (hK.1 ρ₀ _ (Ioo_subset_Icc_self hhalf)).2 hρ₀⟩
  let Q := (X.graph.partDrawing U hU).mapDiffeomorph f hf
  have hQn : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ Q.nhd := fun x y hxy =>
    ⟨hn x y hxy, hDU (mem_image_of_mem _ (hmemD x y hxy))⟩
  have hQd : Q.diagram.IsMeridianDisc ρ p u v := by
    obtain ⟨s, hs, hps, hmeet, hdet⟩ := hd
    refine ⟨s, hs, hps, fun x y hxy hm => hmeet x y hxy ?_, hdet⟩
    change p + x • u + y • v ∈ (X.graph.diagram.restrict hK X.graph.not_isFree).support at hm
    rw [Diagram.support_restrict] at hm
    exact hm.1
  obtain ⟨μ, -, hμ⟩ := Q.exists_isMeridian_of_isMeridianDisc hQd hQn
  refine ⟨p, u, v, μ, hQd, hQn, hμ, ?_⟩
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := hℓ.exists_comp_eq μ
  rw [hℓ.evalLoop_eq μ₀ μ hμ₀', X.evalLoop_neg_map]
  refine X.hasDegree_of_isMeridianDisc hne hd hn fun t => ?_
  show (ι (μ₀ (Circle.exp (2 * Real.pi * t))) : X.toBordismB.carrier) = _
  rw [hι, hμ₀, hμ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show ((f.symm (f (X.graph.partChart U _)) : U) : X.toBordismB.carrier) = _
  rw [f.symm_apply_apply, X.graph.coe_partChart U (hDU (mem_image_of_mem _
    (hmemD _ _ (Real.cos_sq_add_sin_sq _).le))), X.graph.totalChart_eq hne]

include hι hw in
/-- **The triple of a component is admissible**: its class is not integral on a closed curve, or a
ribbon of it has a projective colour. -/
theorem exists_loop_or_projective (hUc : IsConnected (U : Set X.toBordismB.carrier)) :
    (∃ γ : C(Circle, ↥((X.graph.partDrawing U hU).graph.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠
          ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
    ∃ ρ, Projective ((X.graph.partDrawing U hU).diagram.colouring.ribbon ρ) := by
  obtain rfl : w = -(singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
      (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        X.graph.basePoints 1 X.cohomologyClass)) := by rw [hw, neg_neg]
  obtain ⟨x, hx⟩ := hUc.nonempty
  have hUx : connectedComponent x = U :=
    Subset.antisymm (IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ hx)
      (hUc.isPreconnected.subset_connectedComponent hx)
  have hin : Disjoint (connectedComponent x) (range X.toBordismB.inEnd) :=
    disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p
  rcases X.admissible x hin with ⟨y, γ, hy, hγ⟩ | ⟨h, ρ, s, hs, hmem, hproj⟩
  · obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
    have hℓU : ∀ z, (ℓ z : X.toBordismB.carrier) ∈ U := fun z => by
      have h1 : (ℓ 1 : X.toBordismB.carrier) ∈ connectedComponent x := by
        rw [show ℓ 1 = y by simpa using hℓ 0]
        exact hy
      rw [← SetLike.mem_coe, ← hUx, connectedComponent_eq h1]
      exact (isPreconnected_range (continuous_subtype_val.comp ℓ.continuous)).subset_connectedComponent
        ⟨1, rfl⟩ ⟨z, rfl⟩
    have hoff : ∀ z, (⟨(ℓ z).1, hℓU z⟩ : U) ∈ ((X.graph.partDrawing U hU).graph.support)ᶜ :=
      fun z hz => (ℓ z).2 (by rwa [X.graph.support_partDrawing U hU] at hz)
    let ℓ' : C(Circle, ↥((X.graph.partDrawing U hU).graph.support)ᶜ) :=
      ⟨fun z => ⟨⟨(ℓ z).1, hℓU z⟩, hoff z⟩,
        ((continuous_subtype_val.comp ℓ.continuous).subtype_mk _).subtype_mk _⟩
    refine Or.inl ⟨ℓ', fun k hk => hγ (-k) ?_⟩
    rw [X.evalLoop_neg_map, relativeCohomology.evalLoop_congr _ _ γ fun t => Subtype.ext (by
      show (ι (ℓ' (Circle.exp (2 * Real.pi * t))) : X.toBordismB.carrier) = γ t
      rw [hι, ← hℓ]
      rfl)] at hk
    rw [neg_eq_iff_eq_neg.1 hk, ← QuotientAddGroup.mk_neg]
    simp
  · refine Or.inr ?_
    have hmem' : X.graph.diagram.strand ρ s ∈ X.graph.totalChart ⁻¹' U := by
      show X.graph.totalChart (X.graph.diagram.strand ρ s) ∈ (U : Set X.toBordismB.carrier)
      rw [X.graph.totalChart_eq h, ← hUx]
      exact hmem
    set hK := X.graph.separates_preimage U hU
    have hρ : ρ ∉ X.graph.diagram.ribbonsOutside (X.graph.totalChart ⁻¹' U) :=
      Diagram.notMem_ribbonsOutside.2 ((hK.1 ρ s (Ioo_subset_Icc_self hs)).1 hmem')
    refine ⟨(X.graph.diagram.graph.keptRibbon _).symm ⟨ρ, hρ⟩, ?_⟩
    show Projective (X.graph.diagram.colouring.ribbon
      (X.graph.diagram.graph.keptRibbon _ ((X.graph.diagram.graph.keptRibbon _).symm ⟨ρ, hρ⟩)).1)
    rw [Equiv.apply_symm_apply]
    exact hproj

end CGP.DecoratedCobordism

end
