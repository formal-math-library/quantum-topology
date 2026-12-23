/-
The quadratic linking function of a closed 3-manifold is well defined.
-/
import Canon.Bridge.Proofs.Hennings.SurgeryValue
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.DualityOnto
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Parts.Lifts
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Parts.Structures
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Unique
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.PositiveFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Existence

/-!
# The quadratic linking function is well defined

Let `M` be a closed oriented 3-manifold with a complex spin structure and a class `u` of
`H¹(M; ℂ/ℤ)`.  Some compact oriented 4-manifold with the boundary `M` has a complex spin structure
that restricts to the given one and a complex class that lifts the coboundary of `u`: for a
connected `M` the handlebody of a surgery presentation, and in general the disjoint union of those
of the components.  All these 4-manifolds give one value of the quadratic linking function.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_filling`: the 4-manifold.
* `ComparisonTheorems.QuadraticLinking.existsUnique_isLinkingValue`: the quadratic linking function is
  well defined.
* `CGP.existsUnique_isQuadraticLinkingValue`: so is the quadratic correction function.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- A manifold is the disjoint union of two complementary open subsets. -/
def sumComplDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {U V : Opens M} (h : IsCompl (U : Set M) V) : (U ⊕ V) ≃ₘ^∞⟮I, I⟯ M where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := open Classical in fun y => if hy : y ∈ U then .inl ⟨y, hy⟩ else
    .inr ⟨y, h.compl_eq.le hy⟩
  left_inv := by
    rintro (x | x)
    · exact dif_pos x.2
    · exact dif_neg fun hx => disjoint_left.1 h.disjoint hx x.2
  right_inv y := by
    by_cases hy : y ∈ U <;> simp [hy]
  contMDiff_toFun := contMDiff_subtype_val.sumElim contMDiff_subtype_val
  contMDiff_invFun y := by
    classical
    by_cases hy : y ∈ U
    · exact (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1
        (ContMDiff.inl.contMDiffAt.congr_of_eventuallyEq (.of_forall fun z => dif_pos z.2))
    · exact (contMDiffAt_subtype_iff (x := (⟨y, h.compl_eq.le hy⟩ : V))).1
        (ContMDiff.inr.contMDiffAt.congr_of_eventuallyEq
          (.of_forall fun z => dif_neg fun hz => disjoint_left.1 h.disjoint hz z.2))

/-- An open and closed subset which is not everything has fewer components. -/
theorem card_connectedComponents_lt {X : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] {U : Set X} (hU : IsClopen U) (hne : U ≠ univ) :
    Nat.card (ConnectedComponents U) < Nat.card (ConnectedComponents X) := by
  have hc := fun x : U => hU.2.isOpenEmbedding_subtypeVal.image_connectedComponent
    (by simpa using hU.1) x
  let f : ConnectedComponents U → ConnectedComponents X :=
    continuous_subtype_val.connectedComponentsMap
  have hf : ∀ x : U, f x = ((x : X) : ConnectedComponents X) := fun _ => rfl
  have hinj : Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hf, hf, ConnectedComponents.coe_eq_coe, ← hc, ← hc] at hab
    exact ConnectedComponents.coe_eq_coe.2 (Subtype.val_injective.image_injective hab)
  have := Finite.of_injective f hinj
  have := Fintype.ofFinite (ConnectedComponents U)
  have := Fintype.ofFinite (ConnectedComponents X)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective f hinj fun h => ?_
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem U).1 hne
  obtain ⟨a, ha⟩ := h y
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  rw [hf, ConnectedComponents.coe_eq_coe, ← hc] at ha
  obtain ⟨z, -, hz⟩ := ha.ge mem_connectedComponent
  exact hy (hz ▸ z.2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The 3-manifold `(M, o)` bounds a compact 4-manifold with a complex spin structure that restricts
to `τ`, and the coboundaries of all classes lift to complex classes of the pair. -/
private def HasFilling (o : Manifold.Orientation (𝓡 3) M) (τ : SmoothEulerStructure (𝓡 3) M) :
    Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(M, W)) (S : FloerAnalysis.AlmostComplexPair oW),
    o.IsBoundary j oW ∧ FloerAnalysis.RestrictsTo (-o) j S.spinC τ ∧
      ∀ u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1,
        ∃ y, FurtherNotions.IsConnectingLift j u y

/-- Fillings of two parts make a filling. -/
private theorem HasFilling.of_isCompl [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {U V : Opens M} (h : IsCompl (U : Set M) V) {v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hv : IsRelativeVectorField (𝓡 3) v) (hU : IsSummand (𝓡 3) (Subtype.val : U → M))
    (hV : IsSummand (𝓡 3) (Subtype.val : V → M))
    (h₁ : HasFilling (o.restrictOpens U) (mk _ (hv.comp hU)))
    (h₂ : HasFilling (o.restrictOpens V) (mk _ (hv.comp hV))) : HasFilling o (mk v hv) := by
  obtain ⟨W₁, _, _, _, _, _, w₁, j₁, S₁, hj₁, hS₁, hy₁⟩ := h₁
  obtain ⟨W₂, _, _, _, _, _, w₂, j₂, S₂, hj₂, hS₂, hy₂⟩ := h₂
  let f : (U ⊕ V) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := sumComplDiffeomorph h
  let j : C(M, W₁ ⊕ W₂) := ⟨Sum.map j₁ j₂ ∘ f.symm,
    (j₁.continuous.sumMap j₂.continuous).comp f.symm.continuous⟩
  have hf₁ : ∀ x : U, j x = .inl (j₁ x) := fun x =>
    congrArg (Sum.map j₁ j₂) (f.symm_apply_apply (.inl x))
  have hf₂ : ∀ x : V, j x = .inr (j₂ x) := fun x =>
    congrArg (Sum.map j₁ j₂) (f.symm_apply_apply (.inr x))
  have hr : IsCompl (range (Subtype.val : U → M)) (range (Subtype.val : V → M)) := by
    simpa using h
  have hj : o.IsBoundary j (w₁.sum w₂) := (hj₁.sumMap hj₂).comp_of_preserves
    (f.symm.contMDiff.of_le (by simp)) f.symm.toHomeomorph.isEmbedding f.symm.surjective
    (Manifold.Orientation.Preserves.diffeomorph_symm (f := f)
      ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2
        ⟨o.restrictOpens_preserves U, o.restrictOpens_preserves V⟩))
  have hb : FloerAnalysis.IsBoundaryPiece j := ⟨(hS₁.1.1.sumMap hS₂.1.1).comp f.symm.contMDiff,
    ⟨hj.2.1, (isCompact_range j.continuous).isClosed⟩, hj.2.2.2.1,
    fun y => hj.2.2.1.le (mem_range_self y)⟩
  obtain ⟨S, hS⟩ := exists_restrictsTo_of_parts (o := -o) hU hV hr.sup_eq_top (fun _ => rfl)
    (fun _ => rfl) hb hf₁ hf₂ hv hS₁ hS₂
  refine ⟨W₁ ⊕ W₂, _, inferInstance, inferInstance, _, inferInstance, _, j, S, hj, hS, fun u => ?_⟩
  obtain ⟨y₁, hy₁⟩ := hy₁ (singularCohomologyB.map ℤ _ 1 ⟨Subtype.val, continuous_subtype_val⟩ u)
  obtain ⟨y₂, hy₂⟩ := hy₂ (singularCohomologyB.map ℤ _ 1 ⟨Subtype.val, continuous_subtype_val⟩ u)
  exact exists_isConnectingLift_of_parts U.isOpenEmbedding' V.isOpenEmbedding' hr hf₁ hf₂ hy₁ hy₂

/-- A 2-handlebody with the boundary `M` is a filling. -/
private theorem HasFilling.of_isTwoHandlebody [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (τ : SmoothEulerStructure (𝓡 3) M) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} (hL : Kirby.IsTwoHandlebody L W oW) {j : C(M, W)}
    (hj : o.IsBoundary j oW) (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) : HasFilling o τ := by
  obtain ⟨_, T, _, φ, b, η, hW⟩ := hL
  obtain ⟨_, S, _, _, _, hS, _, _⟩ :=
    FurtherNotions.QuadraticCorrection.exists_structures (a := 1) hW hj hjs τ 0
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, j, S, hj, hS, fun u => ?_⟩
  obtain ⟨_, _, _, y, _, _, _, hy⟩ :=
    FurtherNotions.QuadraticCorrection.exists_structures hW hj hjs τ u
  exact ⟨y, hy⟩

variable [T2Space M] [CompactSpace M] [Nonempty M] (o : Manifold.Orientation (𝓡 3) M)
  (τ : SmoothEulerStructure (𝓡 3) M)

/-- **Every closed oriented 3-manifold has a filling**, on which the coboundaries of all classes
lift. -/
theorem exists_filling :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(M, W)) (S : FloerAnalysis.AlmostComplexPair oW),
      o.IsBoundary j oW ∧ FloerAnalysis.RestrictsTo (-o) j S.spinC τ ∧
        ∀ u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1,
          ∃ y, FurtherNotions.IsConnectingLift j u y := by
  show HasFilling o τ
  induction hn : Nat.card (ConnectedComponents M) using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    subst hn
    by_cases hc : ConnectedSpace M
    · obtain ⟨_, _, _, _, hT, h, _, hh, hg⟩ := o.exists_isSurgery (by simp)
      obtain ⟨W, _, _, _, _, _, oW, φ, b, η, j, hW, hjs, hj⟩ :=
        FurtherNotions.SpinSurface.exists_twoHandlebodyData_isBoundaryMap ⟨hT, ⟨h, hh⟩, hg⟩
      lift j to C(M, W) using hjs.continuous
      exact HasFilling.of_isTwoHandlebody τ ⟨inferInstance, _, hT, φ, b, η, hW⟩ hj.1 hjs
    · have hp : ¬ PreconnectedSpace M := fun h => hc { toNonempty := ‹_› }
      rw [preconnectedSpace_iff_clopen] at hp
      push Not at hp
      obtain ⟨U, hU, hU₀, hU₁⟩ := hp
      have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
      have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
      have step : ∀ (A : Opens M) (_ : IsClopen (A : Set M)), (A : Set M).Nonempty →
          (A : Set M) ≠ univ → ∀ σ : SmoothEulerStructure (𝓡 3) A,
            HasFilling (o.restrictOpens A) σ := fun A hA hA₀ hA₁ σ => by
        have : CompactSpace A := isCompact_iff_compactSpace.1 hA.1.isCompact
        have : Nonempty A := hA₀.to_subtype
        exact ih _ (card_connectedComponents_lt hA hA₁) _ σ rfl
      obtain ⟨v, rfl⟩ := Quotient.exists_rep τ
      exact HasFilling.of_isCompl (U := ⟨U, hU.2⟩) (V := ⟨Uᶜ, hU.compl.2⟩) isCompl_compl v.2
        (isSummand_subtypeVal hU.1) (isSummand_subtypeVal hU.compl.1) (step _ hU hU₀ hU₁ _)
        (step _ hU.compl (nonempty_compl.2 hU₁) (fun h => hU₀.ne_empty (compl_univ_iff.1 h)) _)

/-- **The quadratic linking function is well defined.** -/
theorem existsUnique_isLinkingValue
    (x : CGP.IsQuadraticLinkingValue.SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) :
    ∃! q, IsLinkingValue o τ x q := by
  obtain ⟨e, he⟩ := FloerAnalysis.exists_isPositiveFrame { carrier := M, orientation := o }
  obtain ⟨u, hu⟩ := exists_isPoincareDual_eq o x
  obtain ⟨W, _, _, _, _, _, oW, j, S, hj, hS, h⟩ := exists_filling o τ
  obtain ⟨y, hy⟩ := h u
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace oW
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact existsUnique_of_exists_of_unique
    ⟨_, W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, u, y, hz, hj, hS, hc, hu, hy, rfl⟩
    fun _ _ h h' => h.unique he h'

end ComparisonTheorems.QuadraticLinking

/-- **The quadratic correction function is well defined.** -/
theorem CGP.existsUnique_isQuadraticLinkingValue {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [Nonempty M] (o : Manifold.Orientation (𝓡 3) M) (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ∃! ψ, CGP.IsQuadraticLinkingValue o σ w ψ := by
  have := Manifold.metrizableSpace (𝓡 3) M
  obtain ⟨e, he⟩ := FloerAnalysis.exists_isPositiveFrame { carrier := M, orientation := o }
  obtain ⟨x, hx⟩ := IsQuadraticLinkingValue.exists_isPoincareDual finrank_euclideanSpace_fin o w
  obtain ⟨ψ, hψ, -⟩ := ComparisonTheorems.QuadraticLinking.existsUnique_isLinkingValue o σ.conj
    (IsQuadraticLinkingValue.halfHomology M x)
  exact existsUnique_of_exists_of_unique ⟨ψ, x, hx, hψ⟩ fun _ _ h h' => h.unique he h'

end
