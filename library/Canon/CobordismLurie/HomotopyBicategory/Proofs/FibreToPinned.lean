import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full

/-!
# The levels of a bisimplicial space over fixed objects, inside its pinned space

For marks `v` of the vertices of a simplex the row of the pinned space contains the homotopy
fibre over `v` as a union of path components. The inclusion is natural in the simplicial
operators, contains every point with the marks `v`, and is bijective on classes of arrows between
its points.

## Main definitions and results

* `CobordismLurie.markFibre`, `CobordismLurie.markFibreι`, `CobordismLurie.markFibreMap`
* `CobordismLurie.mem_range_markFibreι`
* `CobordismLurie.bijective_mapπ₀_markFibreι`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
  CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie

/-- A constant map from the point into a discrete space is a component inclusion. -/
theorem isComponentInclusion_of_discrete {A : SSet.{u}}
    (hA : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d'), Function.Bijective (A.map θ))
    (i : Δ[0] ⟶ A) : IsComponentInclusion i where
  injective _ := fun _ _ _ => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  mem_range := by
    rintro m s v ⟨t, ht⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0), (hA v.op).1 ?_⟩
    rw [← NatTrans.naturality_apply]
    exact (congrArg _ (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).trans ht

variable (Y : SimplicialObject (SimplicialObject SSet.{u})) {N M : ℕ}

/-- The marks of the vertices, as a point of the powers of the constant space of marks. -/
noncomputable def marksPoint (v : Fin (N + 1) → levelPoint Y 0) :
    (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶
      (vertexRows (discreteSpace (levelPoint Y 0))).obj (op ⦋N⦌) where
  app _ := { app := fun _ => ↾fun _ => v }
  naturality _ _ _ := rfl

/-- The homotopy fibre of the level `N` over marks of its vertices, row by row. -/
noncomputable def markFibre (v : Fin (N + 1) → levelPoint Y 0) : SimplicialObject SSet.{u} :=
  hoPullbackFunctor ((vertexLeg Y).app (op ⦋N⦌))
    (marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌))

/-- The fibre over marks, inside the pinned space. -/
noncomputable def markFibreι (v : Fin (N + 1) → levelPoint Y 0) :
    markFibre Y v ⟶ (pinned Y).obj (op ⦋N⦌) :=
  hoPullbackFunctor.map (𝟙 _) (marksPoint Y v) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)

/-- The marks of the vertices of the image under a simplicial operator. -/
theorem marksPoint_map (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (N + 1) → levelPoint Y 0) :
    marksPoint Y v ≫ (vertexRows (discreteSpace (levelPoint Y 0))).map θ.op =
      marksPoint Y (v ∘ θ.toOrderHom) :=
  rfl

/-- The map of fibres over marks given by a simplicial operator. -/
noncomputable def markFibreMap (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (N + 1) → levelPoint Y 0) :
    markFibre Y v ⟶ markFibre Y (v ∘ θ.toOrderHom) :=
  hoPullbackFunctor.map (Y.map θ.op) (𝟙 _) ((vertexRows (Y _⦋0⦌)).map θ.op)
    ((vertexLeg Y).naturality θ.op).symm
    (by
      rw [Category.assoc, ← (markLeg Y).naturality θ.op, ← Category.assoc, marksPoint_map,
        Category.id_comp])

/-- The inclusions of the fibres are natural in the simplicial operators. -/
theorem markFibreMap_ι (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (N + 1) → levelPoint Y 0) :
    markFibreMap Y θ v ≫ markFibreι Y (v ∘ θ.toOrderHom) =
      markFibreι Y v ≫ (pinned Y).map θ.op :=
  hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ ((vertexLeg Y).naturality θ.op).symm
    ((markLeg Y).naturality θ.op).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (marksPoint_map Y θ v).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The fibre over marks is levelwise a union of path components of the pinned space. -/
theorem isComponentInclusion_markFibreι (v : Fin (N + 1) → levelPoint Y 0) (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((markFibreι Y v).app b) :=
  (IsComponentInclusion.of_isIso (𝟙 _)).hoPullback_map
    (isComponentInclusion_of_discrete
      (fun _ => Function.bijective_id) _)
    (IsComponentInclusion.of_isIso (𝟙 _)) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.comp_id _)

/-- The marks of the vertices of a point of the pinned space. -/
noncomputable def pinnedMarks {b : ℕ} (z : (((pinned Y) _⦋N⦌) _⦋b⦌) _⦋0⦌) :
    Fin (N + 1) → levelPoint Y 0 :=
  (hoPullback.snd _ _).app (op ⦋0⦌) z

/-- The marks in the pinned space are the marks of the vertices. -/
theorem pinnedMarks_apply (z : levelPoint (pinned Y) N) (i : Fin (N + 1)) :
    pinnedMarks Y z i =
      markOf (pinnedMark Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) z) :=
  (congrFun (congrArg (fun k : (pinned Y _⦋N⦌).obj (op ⦋0⦌) ⟶
      (vertexRows (discreteSpace (levelPoint Y 0)) _⦋0⦌).obj (op ⦋0⦌) => k.app (op ⦋0⦌) z)
    (hoPullback.map_snd
      ((Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌))
      (((vertexRows (discreteSpace (levelPoint Y 0))).map
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌))
      (((vertexRows (Y _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌))
        ((vertexLeg Y).naturality (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).symm)
      (congrArg (fun t => t.app (op ⦋0⦌))
        ((markLeg Y).naturality (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).symm))) 0).symm

variable {Y}

/-- A point with the marks of a fibre is in the fibre. -/
theorem mem_range_markFibreι {b : ℕ} {v : Fin (N + 1) → levelPoint Y 0}
    (z : (((pinned Y) _⦋N⦌) _⦋b⦌) _⦋0⦌) (h : pinnedMarks Y z = v) :
    z ∈ Set.range (((markFibreι Y v).app (op ⦋b⦌)).app (op ⦋0⦌)) := by
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback
    (IsComponentInclusion.of_isIso (𝟙 ((Y _⦋N⦌) _⦋b⦌)))
    (isComponentInclusion_of_discrete
      (fun _ => Function.bijective_id)
      ((marksPoint Y v).app (op ⦋b⦌)))
    (IsComponentInclusion.of_isIso (𝟙 _))
    (f' := ((vertexLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
    (g' := ((marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌))).app (op ⦋b⦌))
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
    (SSet.yonedaEquiv.symm z)
    (fun s => ⟨_, rfl⟩)
    (fun s => ⟨s, h.symm.trans ((const_app_vertex _ s).symm.trans
      (congrArg (fun k : Δ[0] ⟶ (vertexRows (discreteSpace (levelPoint Y 0)) _⦋N⦌).obj (op ⦋b⦌) =>
        k.app (op ⦋0⦌) s) (symm_comp_eq_const z (hoPullback.snd
          (((vertexLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
          (((markLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌)))).symm))⟩)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

/-- The marks are constant along the second direction. -/
theorem pinnedMarks_map {b c : ℕ} (φ : ⦋c⦌ ⟶ ⦋b⦌) (z : (((pinned Y) _⦋N⦌) _⦋b⦌) _⦋0⦌) :
    pinnedMarks Y (((pinned Y _⦋N⦌).map φ.op).app (op ⦋0⦌) z) = pinnedMarks Y z :=
  congrArg (fun k : (pinned Y _⦋N⦌).obj (op ⦋b⦌) ⟶
      (vertexRows (discreteSpace (levelPoint Y 0)) _⦋N⦌).obj (op ⦋c⦌) => k.app (op ⦋0⦌) z)
    (hoPullback.map_snd _ _ _ (((vertexLeg Y).app (op ⦋N⦌)).naturality φ.op).symm
      (((markLeg Y).app (op ⦋N⦌)).naturality φ.op).symm)

/-- The points of a fibre have its marks. -/
theorem pinnedMarks_markFibreι {b : ℕ} {v : Fin (N + 1) → levelPoint Y 0}
    (z : ((markFibre Y v) _⦋b⦌) _⦋0⦌) :
    pinnedMarks Y (((markFibreι Y v).app (op ⦋b⦌)).app (op ⦋0⦌) z) = v :=
  congrArg (fun k : (markFibre Y v).obj (op ⦋b⦌) ⟶
      (vertexRows (discreteSpace (levelPoint Y 0)) _⦋N⦌).obj (op ⦋b⦌) => k.app (op ⦋0⦌) z)
    (hoPullback.map_snd _ _ _
      (f := ((vertexLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
      (g := (marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
      (f' := ((vertexLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
      (g' := ((markLeg Y).app (op ⦋N⦌)).app (op ⦋b⦌))
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))

/-- The fibre contains the arrows between its points. -/
theorem containsArrows_markFibreι (v : Fin (N + 1) → levelPoint Y 0) :
    ContainsArrows (markFibreι Y v) := by
  rintro e ⟨x, hx⟩ -
  refine mem_range_markFibreι e ?_
  refine (pinnedMarks_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) e).symm.trans ?_
  exact (congrArg (pinnedMarks Y) hx.symm).trans (pinnedMarks_markFibreι x)

/-- The inclusion of a fibre is bijective on classes of arrows between its points. -/
theorem bijective_mapπ₀_markFibreι (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (v : Fin (N + 1) → levelPoint Y 0) (x y : ((markFibre Y v) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (markFibreι Y v) x y)) := by
  have hφ := isComponentInclusion_markFibreι Y v
  have hK := (isSegalSpace_pinned_row hrows (op ⦋N⦌)).1
  refine ⟨?_, fun c => ?_⟩
  · have := kanComplex_mapSpace hK (((markFibreι Y v).app (op ⦋0⦌)).app (op ⦋0⦌) x)
      (((markFibreι Y v).app (op ⦋0⦌)).app (op ⦋0⦌) y)
    exact injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hφ x y)
  · obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    exact exists_mapπ₀_eq hφ t
      (containsArrows_markFibreι v _ (mem_range_ends hφ t).1 (mem_range_ends hφ t).2)

end CobordismLurie
