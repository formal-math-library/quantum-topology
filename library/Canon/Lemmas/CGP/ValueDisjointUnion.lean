/-
The invariant `Z` is multiplicative for disjoint unions of decorated cobordisms.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.ComponentTransport
import Canon.Lemmas.CGP.FigurePart
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.RelativeModular.UnrolledStabilisation
import Canon.Lemmas.SingularHomology.SumBetti
import Canon.Lemmas.Topology.SumPartsHomeomorph

/-!
# Multiplicativity of `Z`

The components of a disjoint union are the images of the components of the two parts, their
number and the first Betti number add, and so do the weights: the product of a value of `Z` on
each part is a value on the disjoint union.

## Main results

* `CGP.DecoratedCobordism.IsValue.of_parts`: the product of values on two parts is a value.
* `CGP.DecoratedCobordism.IsValue.disjointUnion`: `Z(M₁ ⊔ M₂) = Z(M₁) Z(M₂)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set TopologicalSpace

noncomputable section

namespace CGP

variable {r : ℕ}

/-- Where a figure is a union of two figures, the second of which has no point and no square in
the set `K`, its part in `K` is that of the first figure. -/
theorem ManifoldFigure.part_eq_left {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {T A B : ManifoldFigure r X} {K : Set X}
    (h1 : T.1 = A.1 ∪ B.1) (h2 : T.2 = A.2 ∪ B.2) (hB1 : ∀ z ∈ B.1, z.1 ∉ K)
    (hB2 : ∀ w ∈ B.2, Disjoint (range w.1) K) : T.part K = A.part K := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [ManifoldFigure.part, h1, mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨h, hK⟩ => ⟨h.resolve_right fun hb => hB1 z hb hK, hK⟩,
      fun ⟨h, hK⟩ => ⟨Or.inl h, hK⟩⟩
  · simp only [ManifoldFigure.part, h2, mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨h, hK⟩ =>
        ⟨h.resolve_right fun hb => not_disjoint_iff_nonempty_inter.2 hK (hB2 w hb), hK⟩,
      fun ⟨h, hK⟩ => ⟨Or.inl h, hK⟩⟩

namespace DecoratedCobordism

variable [NeZero r] {E₁ E₁' E₂ E₂' F F' : DecoratedSurface r}

/-- The image of the part in `U` of the graph of one summand is the part of the union in the
image of `U`. -/
theorem map_part_isSame (M : DecoratedCobordism E₁ E₁') (M' : DecoratedCobordism E₂ E₂')
    (X : DecoratedCobordism F F') {j : M.toBordismB.carrier → X.toBordismB.carrier}
    {j' : M'.toBordismB.carrier → X.toBordismB.carrier} (hj : Function.Injective j)
    (hdis : ∀ x y, j x ≠ j' y)
    (h1 : X.graph.figure.1 = (M.graph.figure.map j).1 ∪ (M'.graph.figure.map j').1)
    (h2 : X.graph.figure.2 = (M.graph.figure.map j).2 ∪ (M'.graph.figure.map j').2)
    (U : Set M.toBordismB.carrier) :
    ((M.graph.figure.part U).map j).IsSame (X.graph.figure.part (j '' U)) := by
  have e : X.graph.figure.part (j '' U) = (M.graph.figure.part U).map j := by
    rw [ManifoldFigure.part_eq_left h1 h2 (K := j '' U)]
    · exact RibbonGraphB.ManifoldFigure.part_map (I' := 𝓡∂ (2 + 1)) hj M.graph.figure U
    · rintro _ ⟨z, -, rfl⟩ ⟨x, -, hx⟩
      exact hdis x z.1 hx
    · rintro _ ⟨w, -, rfl⟩
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨x, -, hx⟩
      exact hdis x (w.1 q) hx
  rw [e]
  exact ManifoldFigure.IsSame.refl _

/-- **`Z` of a manifold in two parts.**  Let the manifold of `X` be the disjoint union of the
images of those of `M₁` and `M₂` under orientation-preserving embeddings which carry the two
figures onto that of `X` and pull its class back to the two classes, with the weights adding.  If
`z₁` and `z₂` are values of `Z` on `M₁` and `M₂`, then `z₁ z₂` is a value on `X`. -/
theorem IsValue.of_parts {M₁ : DecoratedCobordism E₁ E₁'} {M₂ : DecoratedCobordism E₂ E₂'}
    {X : DecoratedCobordism F F'} {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}
    (hi₁ : Function.Injective j₁) (hi₂ : Function.Injective j₂)
    (hl₁ : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ x)
    (hl₂ : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ x)
    (ho₁ : M₁.toBordismB.orientation.Preserves X.toBordismB.orientation j₁)
    (ho₂ : M₂.toBordismB.orientation.Preserves X.toBordismB.orientation j₂)
    (hne : ∀ x y, j₁ x ≠ j₂ y) (hcov : range j₁ ∪ range j₂ = univ)
    (hf1 : X.graph.figure.1 = (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1)
    (hf2 : X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2)
    (hp₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j₁
      M₁.cohomologyClass X.cohomologyClass)
    (hp₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j₂
      M₂.cohomologyClass X.cohomologyClass)
    (hw : X.weight = M₁.weight + M₂.weight) {z₁ z₂ : ℂ} (hv₁ : M₁.IsValue z₁)
    (hv₂ : M₂.IsValue z₂) : X.IsValue (z₁ * z₂) := by
  obtain ⟨hr, h4, n₁, U₁, v₁, hc₁, hd₁, hu₁, hN₁, rfl⟩ := hv₁
  obtain ⟨-, -, n₂, U₂, v₂, hc₂, hd₂, hu₂, hN₂, rfl⟩ := hv₂
  have hc₁' : Continuous j₁ := continuous_iff_continuousAt.2 fun x =>
    (hl₁ x).contMDiffAt.continuousAt
  have hc₂' : Continuous j₂ := continuous_iff_continuousAt.2 fun x =>
    (hl₂ x).contMDiffAt.continuousAt
  have hom₁ : IsOpenMap j₁ :=
    (isLocalDiffeomorph_iff.2 hl₁ : IsLocalDiffeomorph _ _ _ j₁).isOpenMap
  have hom₂ : IsOpenMap j₂ :=
    (isLocalDiffeomorph_iff.2 hl₂ : IsLocalDiffeomorph _ _ _ j₂).isOpenMap
  let V₁ : Fin n₁ → Opens X.toBordismB.carrier := fun i => ⟨j₁ '' U₁ i, hom₁ _ (U₁ i).isOpen⟩
  let V₂ : Fin n₂ → Opens X.toBordismB.carrier := fun i => ⟨j₂ '' U₂ i, hom₂ _ (U₂ i).isOpen⟩
  have hdis : ∀ a b, Disjoint (V₁ a : Set X.toBordismB.carrier) (V₂ b) := fun a b =>
    Set.disjoint_left.2 fun _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ => hne x y (hx.trans hy.symm)
  refine ⟨hr, h4, n₁ + n₂, Fin.append V₁ V₂, Fin.append v₁ v₂, fun i => ?_, fun i k hik => ?_,
    ?_, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hc₁ i).image j₁ hc₁'.continuousOn
    | right i =>
      rw [Fin.append_right]
      exact (hc₂ i).image j₂ hc₂'.continuousOn
  · rw [← Opens.coe_disjoint]
    induction i using Fin.addCases with
    | left i =>
      induction k using Fin.addCases with
      | left k =>
        rw [Fin.append_left, Fin.append_left]
        exact (disjoint_image_iff hi₁).2
          (Opens.coe_disjoint.2 (hd₁ i k fun e => hik (congrArg _ e)))
      | right k =>
        rw [Fin.append_left, Fin.append_right]
        exact hdis i k
    | right i =>
      induction k using Fin.addCases with
      | left k =>
        rw [Fin.append_left, Fin.append_right]
        exact (hdis k i).symm
      | right k =>
        rw [Fin.append_right, Fin.append_right]
        exact (disjoint_image_iff hi₂).2
          (Opens.coe_disjoint.2 (hd₂ i k fun e => hik (congrArg _ e)))
  · refine eq_univ_of_forall fun y => ?_
    rcases (hcov ▸ mem_univ y : y ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hu₁.symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨Fin.castAdd n₂ i, by rw [Fin.append_left]; exact ⟨x, hi, rfl⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hu₂.symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨Fin.natAdd n₁ i, by rw [Fin.append_right]; exact ⟨x, hi, rfl⟩⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [show Fin.append v₁ v₂ (Fin.castAdd n₂ i) = v₁ i from Fin.append_left _ _ _]
      exact exists_component_image M₁ X j₁ hi₁ hl₁ ho₁ hp₁ (U₁ i) _
        (congrArg SetLike.coe (Fin.append_left V₁ V₂ i).symm)
        (by rw [Fin.append_left]; exact map_part_isSame M₁ M₂ X hi₁ hne hf1 hf2 (U₁ i)) (hN₁ i)
    | right i =>
      rw [show Fin.append v₁ v₂ (Fin.natAdd n₁ i) = v₂ i from Fin.append_right _ _ _]
      exact exists_component_image M₂ X j₂ hi₂ hl₂ ho₂ hp₂ (U₂ i) _
        (congrArg SetLike.coe (Fin.append_right V₁ V₂ i).symm)
        (by
          rw [Fin.append_right]
          exact map_part_isSame M₂ M₁ X hi₂ (fun x y => (hne y x).symm)
            (hf1.trans (union_comm _ _)) (hf2.trans (union_comm _ _)) (U₂ i)) (hN₂ i)
  · have hb : (bettiNumber 1 X.toBordismB.carrier).toNat =
        (bettiNumber 1 M₁.toBordismB.carrier).toNat +
          (bettiNumber 1 M₂.toBordismB.carrier).toNat := by
      rw [← bettiNumber_eq_of_homotopyEquiv 1
        (Homeomorph.ofIsComplRange hc₁' hc₂' hi₁ hi₂ ⟨disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
          hne a b (ha.trans hb.symm), codisjoint_iff.2 hcov⟩).toHomotopyEquiv]
      refine (congrArg Cardinal.toNat (bettiNumber_sum _ _ 0)).trans (Cardinal.toNat_add ?_ ?_)
      · exact bettiNumber_lt_aleph0_of_compactSpace (𝓡∂ (2 + 1)) 1 _
      · exact bettiNumber_lt_aleph0_of_compactSpace (𝓡∂ (2 + 1)) 1 _
    rw [hb, hw, zpow_add₀ (lambda_mul_deltaPlus_ne_zero h4), pow_add, pow_add, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring

/-- **`Z` is multiplicative.**  If `z₁` and `z₂` are values of `Z` on `M₁` and `M₂`, then
`z₁ z₂` is a value on every disjoint union of `M₁` and `M₂`. -/
theorem IsValue.disjointUnion {M₁ : DecoratedCobordism E₁ E₁'} {M₂ : DecoratedCobordism E₂ E₂'}
    {X : DecoratedCobordism (E₁.sum E₂) (E₁'.sum E₂')} (hX : IsDisjointUnion M₁ M₂ X)
    {z₁ z₂ : ℂ} (hv₁ : M₁.IsValue z₁) (hv₂ : M₂.IsValue z₂) : X.IsValue (z₁ * z₂) := by
  obtain ⟨ψ, ⟨hψo, -, -⟩, hf1, hf2, hp₁, hp₂, hw⟩ := hX
  set j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier := ψ ∘ Sum.inl with hj₁
  set j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier := ψ ∘ Sum.inr with hj₂
  have hi₁ : Function.Injective j₁ := ψ.injective.comp Sum.inl_injective
  have hi₂ : Function.Injective j₂ := ψ.injective.comp Sum.inr_injective
  have hne : ∀ x y, j₁ x ≠ j₂ y := fun x y h => Sum.inl_ne_inr (ψ.injective h)
  have hl₁ : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ x := fun x =>
    isLocalDiffeomorphAt_comp_inl_iff.2 (ψ.isLocalDiffeomorph _)
  have hl₂ : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ x := fun x =>
    isLocalDiffeomorphAt_comp_inr_iff.2 (ψ.isLocalDiffeomorph _)
  have ho₁ : M₁.toBordismB.orientation.Preserves X.toBordismB.orientation j₁ := fun x =>
    (hψo _).comp (Manifold.Orientation.preserves_inl _ _ x) (ψ.mdifferentiable (by simp) _)
      ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero x)
  have ho₂ : M₂.toBordismB.orientation.Preserves X.toBordismB.orientation j₂ := fun x =>
    (hψo _).comp (Manifold.Orientation.preserves_inr _ _ x) (ψ.mdifferentiable (by simp) _)
      ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero x)
  refine IsValue.of_parts hi₁ hi₂ hl₁ hl₂ ho₁ ho₂ hne ?_ hf1 hf2 hp₁ hp₂ hw hv₁ hv₂
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x | x, rfl⟩ := ψ.surjective y
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]

end DecoratedCobordism

end CGP
