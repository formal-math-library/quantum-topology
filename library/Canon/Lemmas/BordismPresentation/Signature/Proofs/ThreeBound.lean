/-
Closed oriented 3-manifolds have componentwise bounding 4-manifolds.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.BordismPresentation.Signature.Componentwise
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Componentwise bounding manifolds of closed 3-manifolds

A connected closed oriented 3-manifold bounds, and the component of the boundary in a bounding
manifold bounds it alone; disjoint unions then give every closed oriented 3-manifold a bounding
4-manifold with one component over each of its components, over either of the two models of
closed 3-manifolds.

## Main results

* `BordismB.ClosedOrientedManifold.exists_componentwise_bounding_of_forall_connected`: a closed
  manifold of any dimension, from its connected parts.
* `BordismB.ClosedOrientedManifold.exists_componentwise_bounding`: over `ℝ³`.
* `BordismB.exists_componentwise_bounding_closedUp`: over the model of closed-up 3-manifolds, so
  every closed-up 3-manifold has a componentwise bounding 4-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace BordismB

section Transfer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E'] in
/-- A compact manifold with a collar of its whole boundary, charted again over the model of a
bounding manifold, is a bounding manifold. -/
theorem exists_bounding_of_collar (oX : Manifold.Orientation J X)
    {ψ : OpenPartialHomeomorph H' (ModelProd (EuclideanHalfSpace 1) H)}
    (hψ : ContMDiffOn J ((𝓡∂ 1).prod I) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn ((𝓡∂ 1).prod I) J ∞ ψ.symm ψ.target)
    (hsrc : ∀ x : X, chartAt H' x x ∈ ψ.source) {c : EuclideanHalfSpace 1 × P → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) J ∞ c) (hci : Injective c)
    (hco : (halfLine.prod o).Reverses oX c) (hb : J.boundary X = c '' {p | p.1.1 0 = 0}) :
    ∃ (B : Bounding I P o) (h : X ≃ₜ B.carrier), ∀ p, B.collar p = h (c p) := by
  have : IsManifold ((𝓡∂ 1).prod I) ∞ (Manifold.ModelChange ψ X hsrc) :=
    Manifold.ModelChange.isManifold J _ hψ hψ' _ _
  let D : X ≃ₘ^∞⟮J, (𝓡∂ 1).prod I⟯ Manifold.ModelChange ψ X hsrc :=
    Manifold.ModelChange.diffeomorph J _ hψ hψ' X hsrc
  refine ⟨{
    carrier := Manifold.ModelChange ψ X hsrc
    orientation := Manifold.ModelChange.orientation (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oX
    collar := fun p => D (c p)
    isLocalDiffeomorph_collar := fun p => (hc p).comp _ _ (D.isLocalDiffeomorph _)
    injective_collar := D.injective.comp hci
    reverses_collar := (Manifold.ModelChange.reverses_equiv_comp_iff (hψ.of_le (by simp))
      (hψ'.of_le (by simp)) (hc.contMDiff.mdifferentiable (by simp))).2 hco
    boundary_eq := by
      rw [← D.image_boundary (by simp), hb, image_image] }, D.toHomeomorph, fun _ => rfl⟩

/-- **A componentwise bounding manifold, moved along an orientation preserving diffeomorphism of
the boundary between two models.** -/
theorem exists_componentwise_of_diffeomorph {Q : Type} [TopologicalSpace Q] [ChartedSpace H' Q]
    [IsManifold J ∞ Q] {o' : Manifold.Orientation J Q}
    {ψ : OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) H)
      (ModelProd (EuclideanHalfSpace 1) H')}
    (hψ : ContMDiffOn ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod J) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod I) ∞ ψ.symm ψ.target)
    (hsrc : ∀ x, x ∈ ψ.source) (e : Q ≃ₘ^∞⟮J, I⟯ P) (he : o'.Preserves o e) (W : Bounding I P o)
    (hW : IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x)) :
    ∃ W' : Bounding J Q o',
      IsComponentwise fun x => W'.collar (Manifold.halfLineMk 0, x) := by
  have hd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod I) ∞
      (Prod.map id e : EuclideanHalfSpace 1 × Q → EuclideanHalfSpace 1 × P) := fun p =>
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
      (e.isLocalDiffeomorph p.2)
  obtain ⟨B, h, hB⟩ := exists_bounding_of_collar (o := o') (c := W.collar ∘ Prod.map id e)
    W.orientation hψ hψ' (fun _ => hsrc _)
    (fun p => (hd p).comp _ _ (W.isLocalDiffeomorph_collar _))
    (W.injective_collar.comp (injective_id.prodMap e.injective))
    (fun p => Manifold.Orientation.PreservesAt.comp (W.reverses_collar _)
      (Manifold.Orientation.Preserves.prodMap (fun t => halfLine.preservesAt_id t) he
        mdifferentiable_id (e.mdifferentiable (by simp)) p)
      ((W.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp)) _)
      ((hd.contMDiff.mdifferentiable (by simp)) p))
    (by
      rw [W.boundary_eq, image_comp]
      congr 1
      ext p
      exact ⟨fun hp => ⟨(p.1, e.symm p.2), hp, Prod.ext rfl (e.apply_symm_apply p.2)⟩,
        by rintro ⟨q, hq, rfl⟩; exact hq⟩)
  refine ⟨B, ?_⟩
  simp only [hB]
  exact hW.comp_homeomorph e.toHomeomorph h

end Transfer

namespace ClosedOrientedManifold

variable {d : ℕ}

/-- A bordism from a closed oriented manifold to the empty one, with the opposite orientation,
is a bounding manifold. -/
theorem exists_bounding_of_bordism {L : ClosedOrientedManifold d} (W₀ : BordismB L (empty d)) :
    ∃ (B : Bounding (𝓡 d) L.carrier L.orientation) (h : W₀.carrier ≃ₜ B.carrier),
      ∀ p, B.collar p = h (W₀.inCollar p) :=
  exists_bounding_of_collar (o := L.orientation) (c := W₀.inCollar) (-W₀.orientation)
    (ψ := (Manifold.halfSpaceProdHomeomorph d).symm.toOpenPartialHomeomorph)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm d ∞ _)
    (Manifold.contMDiffOn_halfSpaceProdHomeomorph d ∞ _) (fun _ => trivial)
    W₀.isLocalDiffeomorph_inCollar W₀.injective_inCollar
    (fun p => by rw [Manifold.Orientation.neg_neg]; exact W₀.preserves_inCollar p)
    (by
      rw [W₀.boundary_eq, show W₀.outCollar '' {p | p.1.1 0 = 0} = ∅ from
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2), union_empty])

/-- A connected closed oriented manifold which bounds has a connected bounding manifold. -/
theorem exists_componentwise_bounding_of_bordism (L : ClosedOrientedManifold d)
    [ConnectedSpace L.carrier] (W₀ : BordismB L (empty d)) :
    ∃ W : Bounding (𝓡 d) L.carrier L.orientation,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) := by
  obtain ⟨B, -, -⟩ := exists_bounding_of_bordism W₀
  let i : L.carrier → B.carrier := fun x => B.collar (Manifold.halfLineMk 0, x)
  have hi : Continuous i :=
    B.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty L.carrier)
  let U : Opens B.carrier := ⟨connectedComponent (i x₀), isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set B.carrier) := isClosed_connectedComponent
  have hmem : ∀ x, x ∈ B.boundaryPart U := fun x =>
    (isPreconnected_range hi).subset_connectedComponent (mem_range_self x₀) (mem_range_self x)
  let v : B.boundaryPart U ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ L.carrier :=
    (Manifold.isLocalDiffeomorph_subtype_val (B.boundaryPart U)).diffeomorphOfBijective
      ⟨Subtype.val_injective, fun x => ⟨⟨x, hmem x⟩, rfl⟩⟩
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : ConnectedSpace (B.boundaryPart U) :=
    v.symm.surjective.connectedSpace v.symm.continuous
  have hcw : IsComponentwise fun x => (B.restrict U hU).collar (Manifold.halfLineMk 0, x) := by
    refine ⟨fun w => ⟨⟨x₀, hmem x₀⟩, ?_⟩, fun x y _ => ?_⟩
    · have : ConnectedSpace (B.restrict U hU).carrier := ‹ConnectedSpace U›
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    · rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
  refine exists_componentwise_of_diffeomorph (J := 𝓡 d)
    (ψ := OpenPartialHomeomorph.refl _) contMDiffOn_id contMDiffOn_id (fun _ => trivial) v.symm
    (Manifold.Orientation.Preserves.diffeomorph_symm
      (L.orientation.restrictOpens_preserves (B.boundaryPart U))) (B.restrict U hU) hcw

/-- A closed oriented manifold each of whose connected parts has a componentwise bounding
manifold has one itself. -/
theorem exists_componentwise_bounding_of_forall_connected (L : ClosedOrientedManifold d)
    (h : ∀ C : ClosedOrientedManifold d, ConnectedSpace C.carrier →
      ∀ j : C.carrier → L.carrier, IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ j → Injective j →
        C.orientation.Preserves L.orientation j →
        ∃ W : Bounding (𝓡 d) C.carrier C.orientation,
          IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x)) :
    ∃ W : Bounding (𝓡 d) L.carrier L.orientation,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) := by
  revert h
  induction L using ClosedOrientedManifold.induction_on_components with
  | hdiff M N φ hφ hM =>
    intro h
    obtain ⟨W, hW⟩ := hM fun C hC j hj hji hjo => h C hC (φ ∘ j)
      (fun x => (hj x).comp _ _ (φ.isLocalDiffeomorph _)) (φ.injective.comp hji)
      (fun x => (hφ _).comp (hjo x) (φ.mdifferentiable (by simp) _)
        ((hj x).mdifferentiableAt (by simp)))
    exact exists_componentwise_of_diffeomorph (J := 𝓡 d) (ψ := OpenPartialHomeomorph.refl _)
      contMDiffOn_id contMDiffOn_id (fun _ => trivial) φ.symm hφ.diffeomorph_symm W hW
  | hempty =>
    intro _
    obtain ⟨W, h, -⟩ := exists_bounding_of_bordism (emptyBordism (empty d) (empty d))
    exact ⟨W, fun w => isEmptyElim (h.symm w), fun x => isEmptyElim x⟩
  | hsum C N hC hN =>
    intro h
    obtain ⟨W, hW⟩ := h C hC Sum.inl (fun x => isLocalDiffeomorphAt_inl x)
      Sum.inl_injective (Manifold.Orientation.preserves_inl _ _)
    obtain ⟨W', hW'⟩ := hN fun C' hC' j hj hji hjo => h C' hC' (Sum.inr ∘ j)
      (fun x => (hj x).comp _ _ (isLocalDiffeomorphAt_inr (j x)))
      (Sum.inr_injective.comp hji)
      (fun x => (Manifold.Orientation.preserves_inr C.orientation N.orientation _).comp (hjo x)
        ((isLocalDiffeomorphAt_inr (j x)).mdifferentiableAt (n := ∞) (by simp))
        ((hj x).mdifferentiableAt (by simp)))
    exact ⟨W.sum W', W.isComponentwise_sum W' hW hW'⟩

/-- A connected closed oriented 3-manifold has a connected bounding 4-manifold. -/
theorem exists_componentwise_bounding_of_connected (L : ClosedOrientedManifold 3)
    [ConnectedSpace L.carrier] : ∃ W : Bounding (𝓡 3) L.carrier L.orientation,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) :=
  (nonempty_bordism_empty_of_connected L).elim L.exists_componentwise_bounding_of_bordism

/-- **Every closed oriented 3-manifold has a componentwise bounding 4-manifold.** -/
theorem exists_componentwise_bounding (L : ClosedOrientedManifold 3) :
    ∃ W : Bounding (𝓡 3) L.carrier L.orientation,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) :=
  L.exists_componentwise_bounding_of_forall_connected fun C _ _ _ _ _ =>
    C.exists_componentwise_bounding_of_connected

end ClosedOrientedManifold

open SignatureQuadric (ClosedModel threeModel contMDiffOn_threeModel contMDiffOn_threeModel_symm
  contMDiffOn_modelProd contMDiff_modelFst contMDiff_modelSnd mem_source_threeModel)

/-- **Every closed oriented 3-manifold over the model of closed-up 3-manifolds has a componentwise
bounding 4-manifold**: the closed-up 3-manifold of any bordism can be completed to a
representative of a 2-morphism with bounding manifolds. -/
theorem exists_componentwise_bounding_closedUp {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [ChartedSpace ClosedModel P]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ P]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P) :
    ∃ W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P o,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) := by
  have hint : ∀ x : P, chartAt ClosedModel x x ∈ threeModel.symm.source := fun x => by
    have h := BoundarylessManifold.isInteriorPoint (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1))) (x := x)
    rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace,
      interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact ⟨⟨h.1, h.2⟩, trivial⟩
  have hm : IsManifold (𝓡 3) ∞ (Manifold.ModelChange threeModel.symm P hint) :=
    Manifold.ModelChange.isManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) _ contMDiffOn_threeModel_symm
      contMDiffOn_threeModel _ _
  let L : ClosedOrientedManifold 3 :=
    { carrier := Manifold.ModelChange threeModel.symm P hint
      orientation := Manifold.ModelChange.orientation
        (contMDiffOn_threeModel_symm.of_le (by simp)) (contMDiffOn_threeModel.of_le (by simp)) o }
  obtain ⟨W, hW⟩ := L.exists_componentwise_bounding
  refine exists_componentwise_of_diffeomorph
    (ψ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod threeModel) ?_ ?_
    (fun x => ⟨trivial, mem_source_threeModel _⟩)
    (Manifold.ModelChange.diffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 3)
      contMDiffOn_threeModel_symm contMDiffOn_threeModel P hint)
    (Manifold.ModelChange.preserves_equiv _ _ o) W hW
  · exact contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      (contMDiffOn_threeModel.comp contMDiff_modelSnd.contMDiffOn fun _ _ =>
        mem_source_threeModel _)
  · exact contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      (contMDiffOn_threeModel_symm.comp contMDiff_modelSnd.contMDiffOn fun _ hx => hx.2)

end BordismB
