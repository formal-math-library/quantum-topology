import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingGrid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingBar

/-!
# Maps into a multi-simplex with a leading block

The maps into a multi-simplex joined from a block `a` and a block `v` are the pairs of maps into
`v` and maps into `a`, over the multi-simplices joined the same way. So an algebra over the maps
into it is an algebra over the maps into `v` of the algebras of the shape of maps into `a`.

## Main definitions

* `Canon.MultiSimplex.leadingOver`, `Canon.MultiSimplex.leadingChains`
* `Canon.SymmetricMonoidalQuasicategory.leadingAlgebra`

## Main results

* `Canon.MultiSimplex.bijective_leadingChains`
* `Canon.SymmetricMonoidalQuasicategory.preservesCocartesian_leadingAlgebra`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace MultiSimplex

variable {r k : ℕ} (a : MultiSimplex r) (v : MultiSimplex k)

/-- The maps into a multi-simplex, moved along an equality. -/
abbrev moveOver {C : Type*} [Category C] {x y : C} (e : x = y) : Over x ⥤ Over y :=
  Over.map (eqToHom e)

theorem moveOver_moveOver {C : Type*} [Category C] {x y : C} (e : x = y) :
    moveOver e ⋙ moveOver e.symm = 𝟭 (Over x) := by
  subst e
  show Over.map (𝟙 x) ⋙ Over.map (𝟙 x) = _
  rw [Over.mapId_eq]
  rfl

/-- A pair of maps into `v` and into `a` as a map into their join, `a` in front. -/
abbrev leadingOver : Over v × Over a ⥤ Over ((joinIndex r k).obj (a, v)) :=
  CategoryTheory.Prod.swap _ _ ⋙
    (moveOver (outerProj_joinIndex a v).symm).prod (moveOver (innerProj_joinIndex a v).symm) ⋙
      joinOver ((joinIndex r k).obj (a, v))

/-- A map into a join as the pair of its two blocks. -/
abbrev leadingSplitOver : Over ((joinIndex r k).obj (a, v)) ⥤ Over v × Over a :=
  splitOver r k ((joinIndex r k).obj (a, v)) ⋙
    (moveOver (outerProj_joinIndex a v)).prod (moveOver (innerProj_joinIndex a v)) ⋙
      CategoryTheory.Prod.swap _ _

theorem leadingSplitOver_leadingOver :
    leadingSplitOver a v ⋙ leadingOver a v = 𝟭 _ := by
  have h₁ := moveOver_moveOver (outerProj_joinIndex a v)
  have h₂ := moveOver_moveOver (innerProj_joinIndex a v)
  show splitOver r k _ ⋙ ((moveOver (outerProj_joinIndex a v) ⋙
    moveOver (outerProj_joinIndex a v).symm).prod (moveOver (innerProj_joinIndex a v) ⋙
      moveOver (innerProj_joinIndex a v).symm)) ⋙ joinOver _ = _
  rw [h₁, h₂]
  exact splitOver_joinOver _

theorem leadingOver_leadingSplitOver :
    leadingOver a v ⋙ leadingSplitOver a v = 𝟭 _ := by
  have h₁ := moveOver_moveOver (outerProj_joinIndex a v).symm
  have h₂ := moveOver_moveOver (innerProj_joinIndex a v).symm
  show CategoryTheory.Prod.swap _ _ ⋙
    ((moveOver (outerProj_joinIndex a v).symm).prod (moveOver (innerProj_joinIndex a v).symm)) ⋙
      Functor.prod' (joinOver ((joinIndex r k).obj (a, v)) ⋙ Over.post (outerProj r k))
        (joinOver ((joinIndex r k).obj (a, v)) ⋙ Over.post (innerProj r k)) ⋙
        (moveOver (outerProj_joinIndex a v)).prod (moveOver (innerProj_joinIndex a v)) ⋙
          CategoryTheory.Prod.swap _ _ = _
  rw [joinOver_post_outer, joinOver_post_inner]
  show CategoryTheory.Prod.swap _ _ ⋙ ((moveOver (outerProj_joinIndex a v).symm ⋙
    moveOver (outerProj_joinIndex a v)).prod (moveOver (innerProj_joinIndex a v).symm ⋙
      moveOver (innerProj_joinIndex a v))) ⋙ CategoryTheory.Prod.swap _ _ = _
  rw [h₁, h₂]
  rfl

/-- The chains of pairs of maps into `v` and `a`, as chains of maps into their join. -/
noncomputable def leadingChains : nerve (Over v)ᵒᵖ ⊗ nerve (Over a)ᵒᵖ ⟶
    nerve (Over ((joinIndex r k).obj (a, v)))ᵒᵖ where
  app m := ↾fun z ↦ (Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over v)).inverse ⋙
    (leadingOver a v).op :)

theorem bijective_leadingChains (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((leadingChains a v).app m) := by
  let inv : (nerve (Over ((joinIndex r k).obj (a, v)))ᵒᵖ).obj m →
      (nerve (Over v)ᵒᵖ ⊗ nerve (Over a)ᵒᵖ).obj m := fun σ ↦
    ((nerveMap (leadingSplitOver a v ⋙ CategoryTheory.Prod.fst _ _).op).app m σ,
      (nerveMap (leadingSplitOver a v ⋙ CategoryTheory.Prod.snd _ _).op).app m σ)
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z ↦ ?_, fun σ ↦ ?_⟩
  · refine Prod.ext ?_ ?_
    · exact congrArg (fun Φ : Over v × Over a ⥤ Over v × Over a ↦
        ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over v)).inverse ⋙
          (Φ ⋙ CategoryTheory.Prod.fst _ _).op :) : ComposableArrows (Over v)ᵒᵖ m.unop.len))
        (leadingOver_leadingSplitOver a v)
    · exact congrArg (fun Φ : Over v × Over a ⥤ Over v × Over a ↦
        ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over v)).inverse ⋙
          (Φ ⋙ CategoryTheory.Prod.snd _ _).op :) : ComposableArrows (Over a)ᵒᵖ m.unop.len))
        (leadingOver_leadingSplitOver a v)
  · exact congrArg (fun Φ : Over ((joinIndex r k).obj (a, v)) ⥤ Over ((joinIndex r k).obj (a, v)) ↦
      (nerveMap Φ.op).app m σ) (leadingSplitOver_leadingOver a v)

/-- Maps of the block `v` commute with joining chains. -/
theorem leadingChains_whiskerRight {v' : MultiSimplex k} (g : v' ⟶ v) :
    nerveMap (Over.map g).op ▷ _ ≫ leadingChains a v =
      leadingChains a v' ≫ nerveMap (Over.map ((joinIndex r k).map
        (CategoryTheory.Prod.mkHom (𝟙 a) g : (a, v') ⟶ (a, v)))).op := by
  have key : (Over.map g).prod (𝟭 (Over a)) ⋙ leadingOver a v = leadingOver a v' ⋙
      Over.map ((joinIndex r k).map (CategoryTheory.Prod.mkHom (𝟙 a) g : (a, v') ⟶ (a, v))) := by
    have hobj : ∀ z, ((Over.map g).prod (𝟭 (Over a)) ⋙ leadingOver a v).obj z =
        (leadingOver a v' ⋙ Over.map ((joinIndex r k).map
          (CategoryTheory.Prod.mkHom (𝟙 a) g : (a, v') ⟶ (a, v)))).obj z := fun z ↦ by
      refine congrArg Over.mk (hom_ext_blocks ?_ ?_)
      · simp [joinOver, outerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]
      · simp [joinOver, innerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]
    refine CategoryTheory.Functor.hext hobj fun x y f ↦ over_hom_heq _ _ (hobj x) (hobj y) ?_
    simp [joinOver]
    exact (Category.id_comp _).symm
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact congrArg (fun Φ : Over v' × Over a ⥤ Over ((joinIndex r k).obj (a, v)) ↦
    ((Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over v')).inverse ⋙ Φ.op :) :
      ComposableArrows (Over ((joinIndex r k).obj (a, v)))ᵒᵖ m.unop.len)) key

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {r k : ℕ} {j : SegalGamma}
  {a : MultiSimplex r} {v : MultiSimplex k}

/-- The shape of the maps into a block. -/
noncomputable abbrev leadingShape (a : MultiSimplex r) :
    nerve (Over a)ᵒᵖ ⟶ nerve (MultiSimplex r)ᵒᵖ :=
  nerveMap (Over.forget a).op

/-- A section over the maps into a join, on pairs of maps into its blocks. -/
noncomputable abbrev leadingBlocks
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j)) :
    NerveSection (pairMap (nerveMap (Over.forget v).op) (leadingShape a) ≫
      nerveMap (joinLeadingOp k r)) ((S.gridDiagram (r + k)).obj j) :=
  T.pullback (leadingChains a v)

variable {S}

theorem isEquivalenceEdge_leadingBlocks
    {T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j)}
    (hT : T.PreservesCocartesian (inert (r + k)))
    (e : (nerve (Over v)ᵒᵖ ⊗ nerve (Over a)ᵒᵖ) _⦋1⦌)
    (h₁ : inert k (chain (nerveMap (Over.forget v).op) e.1).hom)
    (h₂ : inert r (chain (leadingShape a) e.2).hom) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.leadingBlocks T).app (m := op ⦋1⦌) e)) :=
  hT _ (isStronglyCocartesian_forget_op _ _)
    ((inert_joinLeadingOp_map_iff (k := k) (r := r)
      ((chain (pairMap (nerveMap (Over.forget v).op) (leadingShape a)) e).hom)).2 ⟨h₁, h₂⟩)

theorem invertsLeading_leadingBlocks
    {T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j)}
    (hT : T.PreservesCocartesian (inert (r + k))) : S.InvertsLeading (S.leadingBlocks T) :=
  fun x _ he ↦ isEquivalenceEdge_leadingBlocks hT _
    (inert_map_of_fin_one (Over.forget v).op x (i := 0) (i' := 0) (𝟙 _)) he

variable (S)

/-- An algebra over the maps into a join as a section over the maps into `v` of the algebras of
the shape of the maps into `a`. -/
noncomputable def leadingAlgebra
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j))
    (hT : T.PreservesCocartesian (inert (r + k))) :
    NerveSection (nerveMap (Over.forget v).op)
      (((S.shapeAlgebras (leadingShape a)).gridDiagram k).obj j) :=
  S.leadingSplit (S.leadingBlocks T) (invertsLeading_leadingBlocks hT)

theorem leadingJoin_leadingAlgebra
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j))
    (hT : T.PreservesCocartesian (inert (r + k))) :
    S.leadingJoin (S.leadingAlgebra T hT) = S.leadingBlocks T :=
  S.leadingJoin_leadingSplit _ _

/-- The section of algebras of the shape of an algebra is an algebra. -/
theorem preservesCocartesian_leadingAlgebra
    (T : NerveSection (nerveMap (Over.forget ((joinIndex r k).obj (a, v))).op)
      ((S.gridDiagram (r + k)).obj j))
    (hT : T.PreservesCocartesian (inert (r + k))) :
    (S.leadingAlgebra T hT).PreservesCocartesian (inert k) := by
  intro e _ he
  let I := nerve (Over a)ᵒᵖ
  have h₁ : ∀ x : I _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.leadingBlocks T).app
      (m := op ⦋1⦌) ((e, I.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) : (_ ⊗ I) _⦋1⦌))) :=
    fun x ↦ isEquivalenceEdge_leadingBlocks hT _ he
      (inert_map_of_fin_one (Over.forget a).op x (i := 0) (i' := 0) (𝟙 _))
  exact NerveSection.isEquivalenceEdge_pack (F := SegalGamma.gridsAt k j ⋙ S.gridDiagram r)
    (fun _ _ ↦ S.isQuasicategory _) _ (invertsLeading_leadingBlocks hT).invertsAtVertices e
    fun x ↦ SSet.isEquivalenceEdge_mk'_app (h₁ x) _

end SymmetricMonoidalQuasicategory

end Canon
