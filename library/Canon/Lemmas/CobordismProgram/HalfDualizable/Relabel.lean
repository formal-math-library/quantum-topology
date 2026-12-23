import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# Adjoint pairs and relabelling

An adjunction cell has the vertices `b, a, b, a, b`.  A family of maps of the levels of two
bisimplicial spaces, one for each labelling of the vertices and compatible with the simplicial
operators, therefore takes an adjoint pair to an adjoint pair with labels `0 → 1` and `1 → 0`.
When two objects of the full sub-(∞,2)-category on two objects coincide, changing the labels is
such a family, so adjoint endomorphisms of one object are adjoint between its two copies.

## Main definitions and results

* `CobordismProgram.isAdjointPair_of_labelFamily`
* `CobordismProgram.relabelObjects X x h k t`: replace the labels by `t`.
* `CobordismProgram.relabelObjects_comp_map`: it commutes with the simplicial operators.
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

section Family

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  (φ : ∀ k : SimplexCategory, (Fin (k.len + 1) → Fin 2) → (Y.obj (op k) ⟶ Y'.obj (op k)))

/-- **A family of maps indexed by labellings takes adjoint pairs to adjoint pairs.** -/
theorem isAdjointPair_of_labelFamily
    (hφ : ∀ {k k' : SimplexCategory} (θ : k' ⟶ k) (t : Fin (k.len + 1) → Fin 2),
      φ k t ≫ Y'.map θ.op = Y.map θ.op ≫ φ k' (t ∘ θ.toOrderHom))
    {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ ⦋1⦌ ![0, 1]).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ ⦋1⦌ ![1, 0]).app (op ⦋0⦌)).app (op ⦋0⦌) r) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, e', he', hes', het'⟩ := h
  let v : Fin 5 → Fin 2 := ![1, 0, 1, 0, 1]
  let ω' : ((Y' _⦋4⦌) _⦋0⦌) _⦋0⦌ := ((φ ⦋4⦌ v).app (op ⦋0⦌)).app (op ⦋0⦌) ω
  have hedge : ∀ i j : Fin 5, i ≤ j → edgeOf Y' ω' i j =
      ((φ ⦋1⦌ ![v i, v j]).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω i j) := by
    intro i j hij
    refine (congrArg (fun f : Y.obj (op ⦋4⦌) ⟶ _ => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (hφ _ v)).trans ?_
    refine congrArg (fun t => ((φ ⦋1⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω i j)) ?_
    refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    show v (i ⊔ j) = v j
    rw [sup_eq_right.2 hij]
  have htri : ∀ a b c : Fin 5, a ≤ b → b ≤ c → triangleOf Y' ω' a b c =
      ((φ ⦋2⦌ ![v a, v b, v c]).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) := by
    intro a b c hab hbc
    refine (congrArg (fun f : Y.obj (op ⦋4⦌) ⟶ _ => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (hφ _ v)).trans ?_
    refine congrArg (fun t => ((φ ⦋2⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c)) ?_
    refine funext fun i => ?_
    fin_cases i
    · rfl
    · show v (a ⊔ b) = v b
      rw [sup_eq_right.2 hab]
    · show v (a ⊔ b ⊔ c) = v c
      rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]
  -- a face of the image of an arrow between triangles
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (t : Fin 3 → Fin 2) (i : Fin 3) (s : Fin 2 → Fin 2),
      (∀ j, t (i.succAbove j) = s j) →
      (u.map (φ ⦋2⦌ t)).map (Y'.δ i) = (u.map (Y.δ i)).map (φ ⦋1⦌ s) := by
    intro u t i s hs
    obtain rfl : s = t ∘ (SimplexCategory.δ i).toOrderHom := funext fun j => (hs j).symm
    rw [HoArrow.map_map, HoArrow.map_map]
    exact congrArg (fun f => u.map f) (hφ (SimplexCategory.δ i) t)
  refine ⟨ω', (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨e.map (φ ⦋1⦌ ![0, 1]), he.map _, (HoArrow.src_map _ _).trans (congrArg _ hes),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het).trans (hedge 1 2 (by decide)).symm)⟩,
    ⟨e'.map (φ ⦋1⦌ ![1, 0]), he'.map _, (HoArrow.src_map _ _).trans (congrArg _ hes'),
      (HoArrow.tgt_map _ _).trans ((congrArg _ het').trans (hedge 2 3 (by decide)).symm)⟩⟩
  obtain ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA, hB,
    hC, hD, hu, hc, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  rw [htri 3 3 4 le_rfl (by decide), htri 1 3 4 (by decide) (by decide),
    htri 1 2 4 (by decide) (by decide), htri 1 2 2 (by decide) le_rfl,
    htri 0 1 1 (by decide) le_rfl, htri 0 1 3 (by decide) (by decide),
    htri 0 2 3 (by decide) (by decide), htri 2 2 3 le_rfl (by decide),
    htri 0 1 2 (by decide) (by decide), htri 2 3 4 (by decide) (by decide),
    hedge 3 4 (by decide), hedge 1 2 (by decide), hedge 0 1 (by decide), hedge 2 3 (by decide)]
  refine ⟨A.map (φ ⦋2⦌ ![0, 0, 1]), B.map (φ ⦋2⦌ ![0, 1, 1]), C.map (φ ⦋2⦌ ![1, 0, 0]),
    D.map (φ ⦋2⦌ ![1, 1, 0]), T.map (φ ⦋2⦌ ![1, 0, 1]), T'.map (φ ⦋2⦌ ![1, 0, 1]),
    congrArg _ hAs, congrArg _ hAt, congrArg _ hBs, congrArg _ hBt, congrArg _ hCs,
    congrArg _ hCt, congrArg _ hDs, congrArg _ hDt, congrArg _ hTs, congrArg _ hTt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨z.map (φ ⦋1⦌ ![0, 1]), ?_, ?_⟩,
    ⟨w.map (φ ⦋1⦌ ![1, 0]), ?_, ?_⟩⟩
  · have := hT.map (φ ⦋2⦌ ![1, 0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · have := hT'.map (φ ⦋2⦌ ![1, 0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · rw [hδ A _ 0 ![0, 1] (by decide), hA, HoArrow.map_id_arrow]; rfl
  · rw [hδ B _ 2 ![0, 1] (by decide), hB, HoArrow.map_id_arrow]; rfl
  · rw [hδ C _ 2 ![1, 0] (by decide), hC, HoArrow.map_id_arrow]; rfl
  · rw [hδ D _ 0 ![1, 0] (by decide), hD, HoArrow.map_id_arrow]; rfl
  · rw [hδ T' _ 0 ![0, 1] (by decide), hδ C _ 0 ![0, 0] (by decide),
      hδ A _ 2 ![0, 0] (by decide)]
    have e1 : ((T'.map (Y.δ 0)).map (φ ⦋1⦌ ![0, 1])).map (Y'.δ 1) =
        ((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ ⦋0⦌ ![0]) := by
      rw [HoArrow.map_map (φ ⦋1⦌ ![0, 1]), HoArrow.map_map (Y.δ 1)]
      refine congrArg (fun f => (T'.map (Y.δ 0)).map f)
        ((hφ (SimplexCategory.δ 1) ![0, 1]).trans (congrArg (fun t => Y.δ 1 ≫ φ ⦋0⦌ t) ?_))
      exact funext fun j => by fin_cases j; rfl
    have e2 : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ ⦋0⦌ ![0])).map (Y'.σ 0) =
        (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).map (φ ⦋1⦌ ![0, 0]) := by
      rw [HoArrow.map_map (φ ⦋0⦌ ![0]), HoArrow.map_map (Y.σ 0)]
      refine congrArg (fun f => ((T'.map (Y.δ 0)).map (Y.δ 1)).map f)
        ((hφ (SimplexCategory.σ 0) ![0]).trans (congrArg (fun t => Y.σ 0 ≫ φ ⦋1⦌ t) ?_))
      exact funext fun j => by fin_cases j <;> rfl
    rw [e1, e2]
    exact hu.map _
  · rw [hδ T' _ 1 ![1, 1] (by decide), hδ D _ 2 ![1, 1] (by decide),
      hδ B _ 0 ![1, 1] (by decide)]
    exact hc.map _
  · rw [hδ A _ 1 ![0, 1] (by decide), hδ B _ 1 ![0, 1] (by decide)]
    exact hz.map _
  · rw [hδ T _ 0 ![0, 1] (by decide)]
    have := hz'.map (φ ⦋1⦌ ![0, 1])
    rwa [HoArrow.map_id_arrow] at this
  · rw [hδ C _ 1 ![1, 0] (by decide), hδ D _ 1 ![1, 0] (by decide)]
    exact hw.map _
  · rw [hδ T' _ 2 ![1, 0] (by decide)]
    have := hw'.map (φ ⦋1⦌ ![1, 0])
    rwa [HoArrow.map_id_arrow] at this

end Family

section Relabel

variable (X : NUpleSimplicialSpace.{0} 2) (x : Fin 2 → X.Obj) (h : ∀ p, x p = x 0)

/-- Two labels of one object map to the same points. -/
theorem labelPoints_eq_of_forall_eq (k : (Fin 1 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (i j : Fin 2) (h : ∀ p, x p = x 0) :
    ((labelPoints X x).app k).app d i = ((labelPoints X x).app k).app d j := by
  change (X.obj _).map _ ((X.map _).app _ (x i)) = (X.obj _).map _ ((X.map _).app _ (x j))
  rw [h i, h j]

/-- Constant labellings by `t`. -/
def constLabels {k : SimplexCategory} (t : Fin (k.len + 1) → Fin 2) :
    (vertexPower.obj (op k)).obj ((SimplicialObject.const Type).obj (Fin 2)) ⟶
      (vertexPower.obj (op k)).obj ((SimplicialObject.const Type).obj (Fin 2)) where
  app _ := ↾fun _ => t
  naturality _ _ _ := rfl

/-- Replacing the labels keeps the labelled points, when the two objects coincide. -/
theorem constLabels_condition (h : ∀ p, x p = x 0) {k : SimplexCategory}
    (t : Fin (k.len + 1) → Fin 2) (b : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (((vertexPowers 1).map (labelPoints X x)).app (op k)).app b ≫ 𝟙 _ =
      constLabels t ≫ (((vertexPowers 1).map (labelPoints X x)).app (op k)).app b :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    labelPoints_eq_of_forall_eq X x _ d _ _ h)

/-- When the two labelled objects coincide, the labels of the vertices can be replaced by any
others, keeping the point and the paths. -/
def relabelObjects (k : SimplexCategory) (t : Fin (k.len + 1) → Fin 2) :
    (twoObjects X x).obj (op k) ⟶ (twoObjects X x).obj (op k) where
  app b := hoPullback.map (𝟙 _) (constLabels t) (𝟙 _) (by simp)
    (constLabels_condition X x h t _)
  naturality b b' θ := by
    dsimp only [twoObjects, hoPullbackFunctor, Functor.curry_obj_obj_map, Functor.comp_obj,
      Functor.comp_map, Functor.whiskeringLeft_obj_obj]
    erw [hoPullback.map_comp, hoPullback.map_comp]
    congr 1

/-- Relabelling commutes with the simplicial operators. -/
theorem relabelObjects_comp_map {k k' : SimplexCategory} (θ : k' ⟶ k)
    (t : Fin (k.len + 1) → Fin 2) :
    relabelObjects X x h k t ≫ (twoObjects X x).map θ.op =
      (twoObjects X x).map θ.op ≫ relabelObjects X x h k' (t ∘ θ.toOrderHom) := by
  refine NatTrans.ext (funext fun b => ?_)
  dsimp only [relabelObjects, twoObjects, hoPullbackFunctor, Functor.curry_obj_map_app,
    Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
    Functor.whiskeringLeft_obj_map,
    Functor.whiskerLeft_app, NatTrans.comp_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  congr 1

end Relabel

end CobordismProgram
