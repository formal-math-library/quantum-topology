import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Reedy
import Canon.Lemmas.AdditionalLemmas.ReedyPoint.FibrationClass
import Canon.Lemmas.AdditionalLemmas.ReedyPoint.OneObject
import Canon.Lemmas.AdditionalLemmas.ReedyPoint.OneVertexLimit

/-!
# The relative matching map over one object

The cone from the value of a presheaf to its boundary has the restriction maps as its legs.  So over
one object the relative matching map of an edge of presheaves is, up to an isomorphism of its target,
the value of the edge.

## Main results

* `AdditionalLemmas.ReedyPoint.yonedaEquiv_coneCylinder_boundaryCone`
* `AdditionalLemmas.ReedyPoint.toBoundaryValue_mem_iff`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

namespace AdditionalLemmas.ReedyPoint

open SSet InfinityCat

variable {I : Type u} [SmallCategory I] {C : SSet.{u}} (F : nerve Iᵒᵖ ⟶ C) (i : I)

/-- The cylinder of the cone of the values of a presheaf over the boundary of an object. -/
theorem coneCylinder_boundaryCone :
    coneCylinder (boundaryCone F i) = lift (snd _ _) (fst _ _) ≫ boundaryConeNerveMap i ≫ F := by
  have h : SSet.yonedaEquiv.symm (boundaryCone F i) ≫ pullback.fst _ _ =
      curry (fst _ Δ[0] ≫ boundaryConeLegs F i) := by
    rw [boundaryCone, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [coneCylinder, InfinityCat.coneSpaceCylinder]
  refine (congrArg (fun t => _ ≫ _ ≫ uncurry (uncurry t)) h).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ uncurry t) (uncurry_curry _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (uncurry_natural_left _ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ t) (uncurry_curry (boundaryConeNerveMap i ≫ F))).trans ?_
  rfl

/-- The leg of this cone at `u : j ⟶ i` is the edge `F(u)`. -/
theorem yonedaEquiv_coneCylinder_boundaryCone (x : (Over.Boundary i)ᵒᵖ) :
    SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 Δ[1]) ≫
        coneCylinder (boundaryCone F i)) =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ x.unop.obj.hom.op) := by
  rw [coneCylinder_boundaryCone]
  refine congrArg (F.app _) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (coneOfDiagramInitial Over.mkIdTerminal.op (Over.forget i).op).π.app
      ((ObjectProperty.ι _).op.obj x) ≫ ((ObjectProperty.ι _).op ⋙ (Over.forget i).op).map
        (𝟙 x) = 𝟙 _ ≫ x.unop.obj.hom.op ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
    coneOfDiagramInitial_π_app]
  have key : ∀ g : op (Over.mk (𝟙 i)) ⟶ op x.unop.obj,
      (Over.forget i).op.map g = x.unop.obj.hom.op := by
    intro g
    have hg : g.unop.left = x.unop.obj.hom := by
      simpa only [Over.mk_left, Over.mk_hom, Category.comp_id] using Over.w g.unop
    change g.unop.left.op = _
    rw [hg]
  exact (congrArg (· ≫ 𝟙 _) (key _)).trans (Category.comp_id _)

/-- A map to the maps out of `X`, followed by the evaluation at a vertex of `X`. -/
theorem lift_const_uncurry {X Z : SSet.{u}} (ψ : Z ⟶ (ihom X).obj C) (x : X _⦋0⦌) :
    lift (SSet.const x) (𝟙 Z) ≫ uncurry ψ = ψ ≫ evalAt C x := by
  rw [uncurry_eq, evalAt, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const,
    Category.comp_id]

variable {F i}

/-- The edge of the arrow presheaf of `φ` from `(i, 1)` to `(i, 0)` is the value of `φ` at `i`. -/
theorem arrowPresheaf_app {φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌}
    (f : ((i, ULift.up 0) : I × ULift.{u} (Fin 2)) ⟶ (i, ULift.up 1)) (hf : f.1 = 𝟙 i) :
    (arrowPresheaf φ).app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) =
      (evalAt C (ComposableArrows.mk₀ (op i) : (nerve Iᵒᵖ) _⦋0⦌)).app _ φ := by
  have h := congrArg SSet.yonedaEquiv (lift_const_uncurry (SSet.yonedaEquiv.symm φ)
    (ComposableArrows.mk₀ (op i) : (nerve Iᵒᵖ) _⦋0⦌))
  refine Eq.trans ?_ (h.trans ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _))))
  refine congrArg ((uncurry (SSet.yonedaEquiv.symm φ)).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · refine ComposableArrows.ext₁ rfl rfl ?_
    change f.1.op = 𝟙 (op i) ≫ 𝟙 (op i) ≫ 𝟙 (op i)
    rw [hf, Category.comp_id, Category.comp_id]
    rfl
  · refine SSet.stdSimplex.ext _ _ fun j => ?_
    fin_cases j <;> rfl

/-- The ends of the edge `φ` of presheaves at a vertex are the ends of its value there. -/
theorem edgeEndpoint_app {X : SSet.{u}} (φ : ((ihom X).obj C) _⦋1⦌) (k : Fin 2) (x : X _⦋0⦌) :
    (edgeEndpoint φ k).app (op ⦋0⦌) x =
      (SSet.yonedaEquiv.symm ((evalAt C x).app _ φ)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm k) := by
  have h : SSet.yonedaEquiv.symm ((evalAt C x).app _ φ) =
      lift (SSet.const x) (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm φ) := by
    rw [lift_const_uncurry]
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).symm.trans (SSet.yonedaEquiv_comp _ _).symm
  rw [h]
  refine congrArg ((uncurry (SSet.yonedaEquiv.symm φ)).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact (SSet.const_app_vertex x (stdSimplex.obj₀Equiv.symm k : (Δ[1] : SSet.{u}) _⦋0⦌)).symm
  · exact SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm k : (Δ[1] : SSet.{u}) _⦋0⦌) x

section OneObject

variable [Unique I] [Quiver.IsThin I] [C.Quasicategory] {S : FibrationData C}

omit [C.Quasicategory] in
/-- The source and the target of an edge `φ` of presheaves at a vertex, where its value is `f`. -/
theorem edgeEndpoint_eq {X : SSet.{u}} {φ : ((ihom X).obj C) _⦋1⦌} {x : X _⦋0⦌} {a b : C _⦋0⦌}
    (f : Edge a b) (hf : f.edge = (evalAt C x).app _ φ) :
    (edgeEndpoint φ 0).app (op ⦋0⦌) x = a ∧ (edgeEndpoint φ 1).app (op ⦋0⦌) x = b := by
  rw [edgeEndpoint_app, edgeEndpoint_app, ← δ_one_yonedaEquiv, ← δ_zero_yonedaEquiv,
    Equiv.apply_symm_apply, ← hf]
  exact ⟨f.src_eq, f.tgt_eq⟩

/-- The canonical map to the boundary value comes from an edge of cones. -/
theorem exists_edge_toBoundaryValue {J : Type u} [SmallCategory J] (F : nerve Jᵒᵖ ⟶ C) (j : J)
    (h : IsRepresentableAtBoundary F j) :
    ∃ ε : Edge (boundaryCone F j) h.choose, (toBoundaryValue F j h).edge =
      (pullback.snd _ _ : coneSpace (restrictOverBoundary F j) ⟶ C).app _ ε.edge := by
  have := quasicategory_coneSpace (restrictOverBoundary F j)
  have hε : ∃ ε : (coneSpace (restrictOverBoundary F j)) _⦋1⦌,
      (coneSpace _).δ 1 ε = boundaryCone F j ∧ (coneSpace _).δ 0 ε = h.choose :=
    let ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 h.choose_spec).nonempty_edge
      (boundaryCone F j)
    ⟨e.edge, e.src_eq, e.tgt_eq⟩
  exact ⟨Edge.mk hε.choose hε.choose_spec.1 hε.choose_spec.2, rfl⟩

/-- Over one object the relative matching map of an edge of presheaves is its value there. -/
theorem toBoundaryValue_mem_iff (hS : IsClassOfFibrations S.final S.fibrations)
    (φ : ((ihom (nerve Iᵒᵖ)).obj C) _⦋1⦌) {x y : C _⦋0⦌} (f : Edge x y) (i : I)
    (hf : f.edge = (evalAt C (ComposableArrows.mk₀ (op i) : (nerve Iᵒᵖ) _⦋0⦌)).app _ φ)
    (hy : S.IsFibrant y) (h : IsRepresentableAtBoundary (arrowPresheaf φ) (i, ULift.up 1)) :
    (toBoundaryValue (arrowPresheaf φ) (i, ULift.up 1) h).edge ∈ S.fibrations ↔
      f.edge ∈ S.fibrations := by
  let b : (Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2)))ᵒᵖ :=
    op ⟨below i, (objLength_lt_iff _).2 rfl⟩
  let k : (nerve (Over.Boundary ((i, ULift.up 1) : I × ULift.{u} (Fin 2)))ᵒᵖ) _⦋0⦌ :=
    ComposableArrows.mk₀ b
  obtain ⟨ε, hε⟩ := exists_edge_toBoundaryValue (arrowPresheaf φ) (i, ULift.up 1) h
  have hl : f.edge = leg (boundaryCone (arrowPresheaf φ) (i, ULift.up 1)) k :=
    hf.trans ((arrowPresheaf_app (below i).hom rfl).symm.trans
      (yonedaEquiv_coneCylinder_boundaryCone (arrowPresheaf φ) (i, ULift.up 1) b).symm)
  have hx : coneApex (boundaryCone (arrowPresheaf φ) (i, ULift.up 1)) = x := by
    rw [← f.src_eq, hl]
    exact ((MapEdge.component _ (ι₀_coneCylinder _) (ι₁_coneCylinder _) k).src_eq.trans
      (SSet.const_app_vertex _ _)).symm
  have hk : (restrictOverBoundary (arrowPresheaf φ) (i, ULift.up 1)).app _ k = y := by
    rw [← f.tgt_eq, hl]
    exact (MapEdge.component _ (ι₀_coneCylinder _) (ι₁_coneCylinder _) k).tgt_eq.symm
  let t : Edge x (coneApex h.choose) :=
    Edge.mk (toBoundaryValue (arrowPresheaf φ) (i, ULift.up 1) h).edge
      (by rw [hε, ← δ_naturality_apply, ε.src_eq]; exact hx)
      (by rw [hε, ← δ_naturality_apply, ε.tgt_eq]; rfl)
  let g : Edge (coneApex h.choose) y :=
    (MapEdge.component (coneCylinder h.choose) (ι₀_coneCylinder _) (ι₁_coneCylinder _) k).ofEq
      (SSet.const_app_vertex _ _) hk
  exact mem_iff_of_isIso hS (homMk_comp_homMk_of_edge ε k t hε f hl g rfl)
    (isIso_homMk_of_isLimitCone (isTerminalBoundary i) h.choose_spec k g rfl) hy

end OneObject

end AdditionalLemmas.ReedyPoint
