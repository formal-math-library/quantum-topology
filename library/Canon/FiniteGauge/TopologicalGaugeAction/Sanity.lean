/-
Tests of topological actions of a finite gauge group.
-/
import Canon.FiniteGauge.TopologicalGaugeAction
import Canon.Lemmas.ComplementaryLemmas.FiniteGauge.BoundaryComponentAction
import Canon.Lemmas.FiniteGauge.TopologicalGaugeAction
import Canon.Lemmas.FiniteGauge.TorusAction
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Bordism.Cylinder
import Canon.Bordism.Bend
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Two tori and the cylinder

Two tori of opposite orientation bound the cylinder.
-/

noncomputable section

universe u

namespace TopologicalGaugeActionSanity

open FiniteGauge groupCohomology
open scoped Manifold ContDiff

/-- Base points and paths chosen on a compact oriented three-manifold. -/
def domain (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 3) X) : BasedThreeManifold :=
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) X
  { carrier := X
    orientation := o
    base := fun c => (ConnectedComponents.surjective_coe c).choose
    mk_base := fun c => (ConnectedComponents.surjective_coe c).choose_spec
    boundaryPoint := fun j => (ConnectedComponents.surjective_coe j).choose
    mk_boundaryPoint := fun j => (ConnectedComponents.surjective_coe j).choose_spec
    boundaryPath := fun j => Nonempty.some (show Joined _ _ by
      change _ ∈ pathComponent _
      rw [pathComponent_eq_connectedComponent]
      exact ConnectedComponents.coe_eq_coe'.1 (ConnectedComponents.surjective_coe _).choose_spec) }

/-- The three-dimensional torus with chosen base point. -/
def torus : BasedThreeManifold :=
  domain (BordismB.closedFlatTorus 2).carrier (BordismB.closedFlatTorus 2).orientation

/-- The group of order eight and exponent two. -/
abbrev Eight : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

variable {G : Type u} [Group G] [Finite G]

/-- The restriction of a field to a boundary component is the value on the loops of the
component, carried along the chosen path. -/
theorem restriction_loop {D : BasedThreeManifold} (fld : D.Field G)
    (j : ConnectedComponents ((𝓡∂ 3).boundary D.carrier))
    (q : Path (D.boundaryPoint j) (D.boundaryPoint j)) :
    BasedThreeManifold.restriction fld j (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      fld _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((D.boundaryPath j).symm.trans
          ((q.map continuous_subtype_val).trans (D.boundaryPath j))))) := by
  rfl

section Doubled

variable (D : BasedThreeManifold)

/-- The two inclusions of a manifold into two copies of it. -/
def copyMap (b : Bool) : C(D.carrier, D.carrier ⊕ D.carrier) :=
  bif b then ContinuousMap.sumInr else ContinuousMap.sumInl

/-- The side and the underlying point determine a point of two copies. -/
theorem copyMap_isRight (x : D.carrier ⊕ D.carrier) :
    copyMap D x.isRight (Sum.elim id id x) = x := by
  cases x <;> rfl

/-- Each inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_copyMap (b : Bool) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (copyMap D b) := fun x => by
  cases b
  · exact isLocalDiffeomorphAt_inl x
  · exact isLocalDiffeomorphAt_inr x

/-- A point of a copy is on the boundary exactly when the underlying point is. -/
theorem copyMap_mem_boundary (b : Bool) (x : D.carrier) :
    copyMap D b x ∈ (𝓡∂ 3).boundary (D.carrier ⊕ D.carrier) ↔
      x ∈ (𝓡∂ 3).boundary D.carrier :=
  ((isLocalDiffeomorph_copyMap D b x).isBoundaryPoint_iff (by simp)).symm

/-- Points in one component lie on one side, over one component. -/
theorem side_and_fold_of_mk_eq {S : Type} [TopologicalSpace S] (f : C(S, D.carrier ⊕ D.carrier))
    {T : Type} [TopologicalSpace T] (g : C(S, T)) {x y : S}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    (f x).isRight = (f y).isRight ∧ ConnectedComponents.mk (g x) = ConnectedComponents.mk (g y) := by
  have hc := ConnectedComponents.coe_eq_coe'.1 h
  refine ⟨?_, ConnectedComponents.coe_eq_coe'.2 (g.continuous.mapsTo_connectedComponent y hc)⟩
  have hr : Continuous fun z => (f z).isRight :=
    (continuous_isRight : Continuous (Sum.isRight : D.carrier ⊕ D.carrier → Bool)).comp
      f.continuous
  exact isPreconnected_connectedComponent.constant hr.continuousOn hc mem_connectedComponent

/-- The underlying point of a boundary point of two copies. -/
def foldBoundary : C((𝓡∂ 3).boundary (D.carrier ⊕ D.carrier), (𝓡∂ 3).boundary D.carrier) :=
  ⟨fun y => ⟨Sum.elim id id y.1, (copyMap_mem_boundary D y.1.isRight _).1
    (by rw [copyMap_isRight]; exact y.2)⟩, by fun_prop⟩

/-- The copy of the base point depends only on the component. -/
theorem copyMap_base_eq {x y : D.carrier ⊕ D.carrier}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    copyMap D x.isRight (D.base (ConnectedComponents.mk (Sum.elim id id x))) =
      copyMap D y.isRight (D.base (ConnectedComponents.mk (Sum.elim id id y))) := by
  obtain ⟨h1, h2⟩ := side_and_fold_of_mk_eq D (ContinuousMap.id _)
    (⟨Sum.elim id id, by fun_prop⟩ : C(D.carrier ⊕ D.carrier, D.carrier)) h
  exact congrArg₂ (fun b c => copyMap D b (D.base c)) h1 h2

/-- The copy of the chosen path depends only on the boundary component. -/
theorem copyMap_boundaryPath_eq {x y : (𝓡∂ 3).boundary (D.carrier ⊕ D.carrier)}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) (t : unitInterval) :
    copyMap D x.1.isRight (D.boundaryPath (ConnectedComponents.mk (foldBoundary D x)) t) =
      copyMap D y.1.isRight (D.boundaryPath (ConnectedComponents.mk (foldBoundary D y)) t) := by
  obtain ⟨h1, h2⟩ := side_and_fold_of_mk_eq D ⟨Subtype.val, continuous_subtype_val⟩
    (foldBoundary D) h
  exact congrArg₂ (fun b c => copyMap D b (D.boundaryPath c t)) h1 h2

/-- The chosen point of the component of a copied point gives the copy of its base point. -/
theorem copyMap_base_choose (b : Bool) (a : D.carrier) :
    copyMap D (ConnectedComponents.surjective_coe
        (ConnectedComponents.mk (copyMap D b a))).choose.isRight
      (D.base (ConnectedComponents.mk (Sum.elim id id (ConnectedComponents.surjective_coe
        (ConnectedComponents.mk (copyMap D b a))).choose))) =
      copyMap D b (D.base (ConnectedComponents.mk a)) :=
  (copyMap_base_eq D (ConnectedComponents.surjective_coe _).choose_spec).trans
    (by cases b <;> rfl)

/-- Two copies of a manifold, with the choices copied. -/
def doubled : BasedThreeManifold where
  carrier := D.carrier ⊕ D.carrier
  orientation := D.orientation.sum D.orientation
  base c := let x := (ConnectedComponents.surjective_coe c).choose
    copyMap D x.isRight (D.base (ConnectedComponents.mk (Sum.elim id id x)))
  mk_base c := by
    conv_rhs => rw [← (ConnectedComponents.surjective_coe c).choose_spec,
      ← copyMap_isRight D (ConnectedComponents.surjective_coe c).choose]
    exact ConnectedComponents.coe_eq_coe'.2 ((copyMap D _).continuous.mapsTo_connectedComponent _
      (ConnectedComponents.coe_eq_coe'.1 (D.mk_base _)))
  boundaryPoint j := let y := (ConnectedComponents.surjective_coe j).choose
    ⟨copyMap D y.1.isRight (D.boundaryPoint (ConnectedComponents.mk (foldBoundary D y))),
      (copyMap_mem_boundary D _ _).2 (D.boundaryPoint _).2⟩
  mk_boundaryPoint j := by
    let y := (ConnectedComponents.surjective_coe j).choose
    let g : C((𝓡∂ 3).boundary D.carrier, (𝓡∂ 3).boundary (D.carrier ⊕ D.carrier)) :=
      ⟨fun z => ⟨copyMap D y.1.isRight z.1, (copyMap_mem_boundary D _ _).2 z.2⟩, by fun_prop⟩
    have hy : g (foldBoundary D y) = y := Subtype.ext (copyMap_isRight D y.1)
    conv_rhs => rw [← (ConnectedComponents.surjective_coe j).choose_spec]
    change ConnectedComponents.mk (g (D.boundaryPoint _)) = ConnectedComponents.mk y
    conv_rhs => rw [← hy]
    exact ConnectedComponents.coe_eq_coe'.2 (g.continuous.mapsTo_connectedComponent _
      (ConnectedComponents.coe_eq_coe'.1 (D.mk_boundaryPoint _)))
  boundaryPath j :=
    let y := (ConnectedComponents.surjective_coe j).choose
    ((D.boundaryPath (ConnectedComponents.mk (foldBoundary D y))).map
      (copyMap D y.1.isRight).continuous).cast rfl
        (copyMap_base_choose D y.1.isRight
          (D.boundaryPoint (ConnectedComponents.mk (foldBoundary D y))))

/-- Each copy is embedded with its choices. -/
def doubledEmbedding (b : Bool) : (doubled D).Embedding D where
  toFun := copyMap D b
  isLocalDiffeomorph := isLocalDiffeomorph_copyMap D b
  injective := by cases b; exacts [Sum.inl_injective, Sum.inr_injective]
  preserves := by
    cases b
    exacts [Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _]
  base_eq c := (copyMap_base_choose D b (D.base c)).trans
    (congrArg _ (congrArg D.base (D.mk_base c)))
  boundaryPath_eq j h t := by
    let u : (𝓡∂ 3).boundary (D.carrier ⊕ D.carrier) := ⟨copyMap D b (D.boundaryPoint j), h⟩
    refine (copyMap_boundaryPath_eq D
      (ConnectedComponents.surjective_coe (ConnectedComponents.mk u)).choose_spec t).trans ?_
    have h3 : ConnectedComponents.mk (foldBoundary D u) = j := by
      conv_rhs => rw [← D.mk_boundaryPoint j]
      refine congrArg _ (Subtype.ext ?_)
      cases b <;> rfl
    rw [h3]
    cases b <;> rfl

end Doubled

section Choices

variable (D : BasedThreeManifold)

/-- Different components have different base points. -/
theorem base_injective : Function.Injective D.base := fun c c' h => by
  rw [← D.mk_base c, h, D.mk_base]

/-- A compact manifold has finitely many components. -/
theorem finite_connectedComponents : Finite (ConnectedComponents D.carrier) :=
  have : LocallyConnectedSpace D.carrier :=
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) D.carrier
    inferInstance
  inferInstance

/-- A component of the boundary has its point in it, so different components of the boundary
have different points. -/
theorem boundaryPoint_injective : Function.Injective D.boundaryPoint := fun j j' h => by
  rw [← D.mk_boundaryPoint j, h, D.mk_boundaryPoint]

/-- An embedded part has no more components than the whole: its base points go to different
base points. -/
theorem card_connectedComponents_le (D₁ : BasedThreeManifold) (e : D.Embedding D₁) :
    Nat.card (ConnectedComponents D₁.carrier) ≤ Nat.card (ConnectedComponents D.carrier) := by
  have := finite_connectedComponents D
  refine Nat.card_le_card_of_injective (fun c => ConnectedComponents.mk (e.toFun (D₁.base c)))
    fun c c' h => base_injective D₁ (e.injective ?_)
  rw [← e.base_eq c, ← e.base_eq c']
  exact congrArg D.base h

/-- An embedded part is open and closed. -/
theorem isClopen_range (D₁ : BasedThreeManifold) (e : D.Embedding D₁) :
    IsClopen (Set.range e.toFun) :=
  ⟨(isCompact_range e.isLocalDiffeomorph.contMDiff.continuous).isClosed,
    e.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩

/-- The whole is embedded in itself. -/
def idEmbedding : D.Embedding D where
  toFun := id
  isLocalDiffeomorph := (Diffeomorph.refl (𝓡∂ 3) D.carrier ∞).isLocalDiffeomorph
  injective := Function.injective_id
  preserves := Manifold.Orientation.preserves_diffeomorph_refl D.orientation
  base_eq c := congrArg D.base (D.mk_base c)
  boundaryPath_eq j h t := by
    have hj : ConnectedComponents.mk
        (⟨id (D.boundaryPoint j : D.carrier), h⟩ : (𝓡∂ 3).boundary D.carrier) = j :=
      D.mk_boundaryPoint j
    rw [hj]
    rfl

/-- The torus has no boundary, so no chosen points on it, and one base point. -/
theorem torus_choices :
    IsEmpty (ConnectedComponents ((𝓡∂ 3).boundary torus.carrier)) ∧
      Nat.card (ConnectedComponents torus.carrier) = 1 := by
  refine ⟨⟨fun j => ?_⟩, ?_⟩
  · have hj := (torus.boundaryPoint j).2
    change _ ∈ (𝓡∂ 3).boundary (BordismB.closedFlatTorus 2).carrier at hj
    rw [(BordismB.closedFlatTorus 2).boundary_eq] at hj
    rcases hj with ⟨p, -⟩ | ⟨p, -⟩ <;> exact isEmptyElim p.2
  · have : PathConnectedSpace (Manifold.FlatTorus 3) := Manifold.FlatTorus.pathConnectedSpace 3
    have : PathConnectedSpace torus.carrier := this
    exact Nat.card_eq_one_iff_unique.2
      ⟨inferInstance, ⟨ConnectedComponents.mk Classical.ofNonempty⟩⟩

/-- Two copies of the torus are no embedded part of the torus. -/
theorem isEmpty_embedding_doubled_torus : IsEmpty (torus.Embedding (doubled torus)) := by
  refine ⟨fun e => ?_⟩
  have h1 := card_connectedComponents_le torus (doubled torus) e
  rw [torus_choices.2] at h1
  have : Finite (ConnectedComponents (doubled torus).carrier) :=
    finite_connectedComponents (doubled torus)
  let f : Bool → ConnectedComponents (doubled torus).carrier := fun b =>
    ConnectedComponents.mk (copyMap torus b (Classical.choice (by
      have : PathConnectedSpace torus.carrier := Manifold.FlatTorus.pathConnectedSpace 3
      infer_instance)))
  have hf : Function.Injective f := fun b b' h => by
    have := (side_and_fold_of_mk_eq torus (ContinuousMap.id _)
      (ContinuousMap.id (torus.carrier ⊕ torus.carrier)) h).1
    cases b <;> cases b' <;> first | rfl | exact Bool.noConfusion this
  have h2 := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at h2
  omega

end Choices

section Vanishing

/-- The three-dimensional torus as a closed oriented manifold. -/
def threeTorus : BordismB.ClosedOrientedManifold 3 :=
  ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩

/-- The cylinder over the torus, with both ends outgoing. -/
def bentCylinder : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    (threeTorus.sum threeTorus.reverse) :=
  (BordismB.cylinder threeTorus).bendIn

/-- The two ends of the cylinder, with chosen base points. -/
def torusPair : BasedThreeManifold :=
  domain (Manifold.OverHalfSpace 3 (threeTorus.sum threeTorus.reverse).carrier)
    (Manifold.OverHalfSpace.orientation 3 (threeTorus.sum threeTorus.reverse).orientation)

/-- The two tori as the boundary of the cylinder. -/
def pairEnd : C(torusPair.carrier, bentCylinder.carrier) :=
  bentCylinder.outEnd.comp
    ⟨(Manifold.OverHalfSpace.diffeomorph 3 (threeTorus.sum threeTorus.reverse).carrier ∞).symm,
      (Manifold.OverHalfSpace.diffeomorph 3
        (threeTorus.sum threeTorus.reverse).carrier ∞).symm.continuous⟩

/-- The two tori have two components. -/
theorem card_connectedComponents_torusPair :
    Nat.card (ConnectedComponents torusPair.carrier) = 2 := by
  have : PathConnectedSpace threeTorus.carrier := Manifold.FlatTorus.pathConnectedSpace 3
  let f : threeTorus.carrier ⊕ threeTorus.carrier → Bool := Sum.isRight
  let t : threeTorus.carrier := Classical.ofNonempty
  refine Eq.trans (Nat.card_congr (α := ConnectedComponents (threeTorus.carrier ⊕ threeTorus.carrier))
    (β := Bool) ?_) (by simp [Nat.card_eq_fintype_card])
  refine
    { toFun := continuous_isRight.connectedComponentsLift
      invFun := fun b => ConnectedComponents.mk (bif b then Sum.inr t else Sum.inl t)
      left_inv := fun c => ?_
      right_inv := fun b => by cases b <;> rfl }
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hp : ∀ g : C(threeTorus.carrier, threeTorus.carrier ⊕ threeTorus.carrier), ∀ a a',
      ConnectedComponents.mk (g a) = ConnectedComponents.mk (g a') := fun g a a' =>
    ConnectedComponents.coe_eq_coe'.2 (g.continuous.mapsTo_connectedComponent a'
      (PreconnectedSpace.connectedComponent_eq_univ a' ▸ Set.mem_univ a))
  cases x
  · exact hp ⟨Sum.inl, continuous_inl⟩ t _
  · exact hp ⟨Sum.inr, continuous_inr⟩ t _

end Vanishing

end TopologicalGaugeActionSanity

end
