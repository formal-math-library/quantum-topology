import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictEdges
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipEvaluation

/-!
# Legs of diagrams of chains

A morphism of the indexing category gives every diagram of chains an arrow between its values,
and these arrows are natural in the diagram: a transformation gives at the morphism a square,
made of the two triangles of chains that repeat its source or its target.

## Main definitions

* `HigherFusion.SplitColimits.chainArrow f hX`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.NUpleSimplicialSpace (homSpaceMap objMap)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- The replacement, as a 2-uple simplicial space. -/
abbrev replaced (X : NUpleSimplicialSpace.{0} 2) : NUpleSimplicialSpace.{0} 2 :=
  Canon.InjectiveReplacement.obj X

/-- The point of a cell at a map of indices. -/
def cellClass {b k : Fin 2 → SimplexCategory} (g : b ⟶ k) :
    (((NUpleSimplicialSpace.cell.{0} 2).obj k).obj (op b)) _⦋0⦌ :=
  ⟨Quot.mk _ g⟩

/-- The generic point. -/
def simplexPoint : (Δ[0] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)

/-- Components of transformations of diagrams of simplicial sets commute with the maps. -/
theorem map_app_apply {D : Type} [SmallCategory D] {P Q : D ⥤ SSet.{0}} (f : P ⟶ Q) {d d' : D}
    (u : d ⟶ d') (m : SimplexCategoryᵒᵖ) (z : (P.obj d).obj m) :
    (Q.map u).app m ((f.app d).app m z) = (f.app d').app m ((P.map u).app m z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality u) m) z).symm

section Values

variable {S X : NUpleSimplicialSpace.{0} 2} {k b b' : Fin 2 → SimplexCategory}

/-- The generic vertex at a vertex of the shape and a map to a cell. -/
def valuePoint (σ : (S.obj (op b)) _⦋0⦌) (g : b ⟶ k) :
    (((S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k) ⋙ tensorRight Δ[0]).obj (op b)) _⦋0⦌ :=
  ((σ, cellClass g), simplexPoint)

/-- The value of a vertex of diagrams at a vertex of the shape and a map to its cell. -/
def value (φ : ((coherentHom (𝟭 _) S X).obj (op k)) _⦋0⦌) (σ : (S.obj (op b)) _⦋0⦌)
    (g : b ⟶ k) : ((replaced X).obj (op b)) _⦋0⦌ :=
  let f : (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k) ⋙ tensorRight Δ[0] ⟶
      Canon.InjectiveReplacement.obj X :=
    (Bridge.coherentNatIso (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k) X).hom.app (op ⦋0⦌) φ
  (f.app (op b)).app (op ⦋0⦌) (valuePoint σ g)

/-- Values are natural in the index. -/
theorem value_map (φ : ((coherentHom (𝟭 _) S X).obj (op k)) _⦋0⦌)
    (σ : (S.obj (op b)) _⦋0⦌) (g : b ⟶ k) (u : b' ⟶ b) :
    ((replaced X).map u.op).app (op ⦋0⦌) (value φ σ g) =
      value φ ((S.map u.op).app (op ⦋0⦌) σ) (u ≫ g) :=
  let P := (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k) ⋙ tensorRight Δ[0]
  let f : P ⟶ Canon.InjectiveReplacement.obj X :=
    (Bridge.coherentNatIso (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k) X).hom.app (op ⦋0⦌) φ
  have h : (P.map u.op).app (op ⦋0⦌) (valuePoint σ g) =
      valuePoint ((S.map u.op).app (op ⦋0⦌) σ) (u ≫ g) := rfl
  (map_app_apply f u.op (op ⦋0⦌) (valuePoint σ g)).trans
    (congrArg ((f.app (op b')).app (op ⦋0⦌)) h)

/-- The value of an image is the value at the composite map to the cell. -/
theorem value_act {k' : Fin 2 → SimplexCategory} (h : k' ⟶ k)
    (φ : ((coherentHom (𝟭 _) S X).obj (op k)) _⦋0⦌) (σ : (S.obj (op b)) _⦋0⦌) (g : b ⟶ k') :
    value (((coherentHom (𝟭 _) S X).map h.op).app (op ⦋0⦌) φ) σ g = value φ σ (g ≫ h) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Bridge.precomp_coherentNatIso (S ◁ (NUpleSimplicialSpace.cell.{0} 2).map h) X) (op ⦋0⦌)) φ
  exact congrArg (fun f : (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj k') ⋙ tensorRight Δ[0] ⟶
      Canon.InjectiveReplacement.obj X => (f.app (op b)).app (op ⦋0⦌) (valuePoint σ g)) e

/-- The map to the zero index is unique. -/
theorem value_congr (φ : ((coherentHom (𝟭 _) S X).obj (op (zeroIndex 2))) _⦋0⦌)
    {σ σ' : (S.obj (op b)) _⦋0⦌} (h : σ = σ') (g g' : b ⟶ zeroIndex 2) :
    value φ σ g = value φ σ' g' := by
  subst h
  rw [hom_zeroIndex_ext g g']

end Values

/-- The index of the chains of a length. -/
abbrev edgeIndex (m : SimplexCategory) : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (m, zeroIndex 1)

/-- The maps of those indices. -/
abbrev edgeMap {m m' : SimplexCategory} (θ : m ⟶ m') : edgeIndex m ⟶ edgeIndex m' :=
  (consFunctor 1).map ((θ, 𝟙 _) : (m, zeroIndex 1) ⟶ (m', zeroIndex 1))

/-- Those maps compose. -/
theorem edgeMap_comp {m m' m'' : SimplexCategory} (θ : m ⟶ m') (θ' : m' ⟶ m'') :
    edgeMap θ ≫ edgeMap θ' = edgeMap (θ ≫ θ') := by
  rw [edgeMap, edgeMap, ← Functor.map_comp]
  rfl

variable {B : Type} [SmallCategory B] {X : NUpleSimplicialSpace.{0} 2}

/-- A morphism, as a chain. -/
def arrowChain {i j : B} (f : i ⟶ j) : ((chainShape B).obj (op (edgeIndex ⦋1⦌))) _⦋0⦌ :=
  ComposableArrows.mk₁ f

/-- The constant chain at an object. -/
def constChain (j : B) (m : SimplexCategory) :
    ((chainShape B).obj (op (edgeIndex m))) _⦋0⦌ :=
  (Functor.const _).obj j

/-- At a constant map the chain of a morphism is constant. -/
theorem arrowChain_restrict_const {i j : B} (f : i ⟶ j) (m : SimplexCategory) (v : Fin 2) :
    (((chainShape B).map (edgeMap (SimplexCategory.const m ⦋1⦌ v)).op).app (op ⦋0⦌)
      (arrowChain f)) = constChain (![i, j] v) m := by
  fin_cases v
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((ComposableArrows.mk₁ f).map_id 0).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((ComposableArrows.mk₁ f).map_id 1).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Constant chains restrict to constant chains. -/
theorem constChain_restrict (j : B) {b : Fin 2 → SimplexCategory} (m : SimplexCategory)
    (u : b ⟶ edgeIndex m) :
    ((chainShape B).map u.op).app (op ⦋0⦌) (constChain j m) =
      ((pointChain j).app (op b)).app (op ⦋0⦌) PUnit.unit :=
  rfl

/-- The value of a diagram at the morphism, as an edge. -/
def legEdge {i j : B} (f : i ⟶ j) (x : (coherentHom (𝟭 _) (chainShape B) X).Obj) :
    ((replaced X).zeroSlice _⦋1⦌) _⦋0⦌ :=
  value x (arrowChain f) (toZero _)

/-- The image of an object, as a value. -/
theorem objZero_evalChain (j : B) (x : (coherentHom (𝟭 _) (chainShape B) X).Obj) :
    (replaced X).objZero (objMap (evalChain j X) x) =
      value x (constChain j ⦋0⦌) (toZero _) := by
  have h : objMap (evalChain j X) x =
      value x (((pointChain j).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) (𝟙 _) := rfl
  rw [h]
  exact (value_map x _ _ (toZero (edgeIndex ⦋0⦌))).trans
    (value_congr x rfl _ _)

/-- The ends of the value at a morphism. -/
theorem edgeVertex_legEdge {i j : B} (f : i ⟶ j)
    (x : (coherentHom (𝟭 _) (chainShape B) X).Obj) (v : Fin 2) :
    ((replaced X).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) (legEdge f x) =
      (replaced X).objZero (objMap (evalChain (![i, j] v) X) x) :=
  (value_map x _ _ (edgeMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))).trans
    ((value_congr x (arrowChain_restrict_const f ⦋0⦌ v) _ _).trans
      (objZero_evalChain _ x).symm)

/-- The class of the value at a morphism. -/
def legClass {i j : B} (f : i ⟶ j) (x : (coherentHom (𝟭 _) (chainShape B) X).Obj) :
    hoCat.mk (objMap (evalChain i X) x) ⟶ hoCat.mk (objMap (evalChain j X) x) :=
  hoCat.homOfEdge (legEdge f x) (edgeVertex_legEdge f x 0) (edgeVertex_legEdge f x 1)

variable (hX : IsCompleteNFoldSegal X)

include hX

/-- Between diagrams the ends of edges are a fibration. -/
theorem fibration_zeroSlice_ends (S : NUpleSimplicialSpace.{0} 2) :
    Fibration (lift
      ((coherentHom (𝟭 _) S X).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((coherentHom (𝟭 _) S X).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) := by
  have := fibration_cellEnds (Canon.InjectiveReplacement.isInjectivelyFibrant
    fun K => hX.2.1 K.unop) (zeroIndex 1) S
  let e₀ := Bridge.coherentNatIso (S ⊗ cellAt (zeroIndex 1) 0) X
  let e₁ := Bridge.coherentNatIso (S ⊗ cellAt (zeroIndex 1) 1) X
  refine (SSet.modelCategoryQuillen.fibration_iff _).2 ?_
  refine (MorphismProperty.arrow_mk_iso_iff (J.rlp) (Arrow.isoMk e₁ (e₀ ⊗ᵢ e₀)
    (lift_ends_coherentNatIso (zeroIndex 1) S).symm)).2 ?_
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 ‹_›

/-- The arrows between values at the ends of a morphism are natural. -/
theorem legClass_naturality {i j : B} (f : i ⟶ j)
    {x y : (coherentHom (𝟭 _) (chainShape B) X).Obj} (g : hoCat.mk x ⟶ hoCat.mk y) :
    (hoCat.map (evalChain i X)).map g ≫ legClass f y =
      legClass f x ≫ (hoCat.map (evalChain j X)).map g := by
  have := fibration_zeroSlice_ends hX (chainShape B)
  obtain ⟨e, hs, ht, rfl⟩ := exists_homOfEdge_eq
    (isNFoldSegal_coherentHom hX (chainShape B)).isSegalSpace_zeroSlice g
  let G := replaced X
  let W : ∀ {m : SimplexCategory} (_ _ : m ⟶ ⦋1⦌), (G.obj (op (edgeIndex m))) _⦋0⦌ :=
    fun θ η => value e (((chainShape B).map (edgeMap θ).op).app (op ⦋0⦌) (arrowChain f))
      (edgeMap η)
  have hW : ∀ {m m' : SimplexCategory} (δ : m' ⟶ m) (θ η : m ⟶ ⦋1⦌),
      (G.zeroSlice.map δ.op).app (op ⦋0⦌) (W θ η) = W (δ ≫ θ) (δ ≫ η) := fun δ θ η => by
    refine (value_map e _ _ (edgeMap δ)).trans ?_
    refine congrArg₂ (value e) ?_ (edgeMap_comp δ η)
    rfl
  have hend : ∀ v : Fin 2, ((coherentHom (𝟭 _) (chainShape B) X).map
      (edgeMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op).app (op ⦋0⦌) e =
        ((coherentHom (𝟭 _) (chainShape B) X).map (toZero (edgeIndex ⦋0⦌)).op).app (op ⦋0⦌)
          (![x, y] v) := fun v => by
    fin_cases v
    exacts [hs, ht]
  have hleg : ∀ (m : SimplexCategory) (θ : m ⟶ ⦋1⦌) (v : Fin 2),
      W θ (SimplexCategory.const m ⦋1⦌ v) =
        value (![x, y] v) (((chainShape B).map (edgeMap θ).op).app (op ⦋0⦌) (arrowChain f))
          (toZero _) := fun m θ v => by
    have h : edgeMap (SimplexCategory.const m ⦋1⦌ v) =
        edgeMap (SimplexCategory.const m ⦋0⦌ 0) ≫
          edgeMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) :=
      (edgeMap_comp (SimplexCategory.const m ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm
    refine (congrArg (value e _) h).trans ?_
    refine (value_act _ e _ _).symm.trans ?_
    rw [hend v]
    exact (value_act _ _ _ _).trans (value_congr _ rfl _ _)
  have hev : ∀ v : Fin 2, W (SimplexCategory.const ⦋1⦌ ⦋1⦌ v) (𝟙 _) =
      (((zeroSliceMap (evalChain (![i, j] v) X)).app (op ⦋1⦌)).app (op ⦋0⦌) e) := fun v => by
    refine (congrArg₂ (value e) (arrowChain_restrict_const f ⦋1⦌ v)
      (show edgeMap (𝟙 ⦋1⦌) = 𝟙 _ from (consFunctor 1).map_id _)).trans ?_
    rfl
  have hid : edgeMap (𝟙 ⦋1⦌) = 𝟙 _ := (consFunctor 1).map_id _
  have harrow : W (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = legEdge f x ∧
      W (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) = legEdge f y := by
    constructor <;>
    · refine (hleg _ _ _).trans (value_congr _ ?_ _ _)
      rw [hid, op_id, (chainShape B).map_id]
      rfl
  have hv : ∀ (θ η : ⦋2⦌ ⟶ ⦋1⦌) (a : Fin 3),
      triangleVertex G.zeroSlice (W θ η) a =
        G.objZero (objMap (evalChain (![i, j] (θ.toOrderHom a)) X)
          (![x, y] (η.toOrderHom a))) := fun θ η a => by
    refine (hW _ θ η).trans ?_
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ a ≫ η =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (η.toOrderHom a) from rfl,
      show SimplexCategory.const ⦋0⦌ ⦋2⦌ a ≫ θ =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (θ.toOrderHom a) from rfl, hleg]
    exact (value_congr _ (arrowChain_restrict_const f ⦋0⦌ _) _ _).trans
      (objZero_evalChain _ _).symm
  refine (congrArg (· ≫ legClass f y) (map_homOfEdge (evalChain i X) e hs ht)).trans
    (Eq.trans ?_ (congrArg (legClass f x ≫ ·) (map_homOfEdge (evalChain j X) e hs ht)).symm)
  let t₁ := W (SimplexCategory.σ 0) (SimplexCategory.σ 1)
  let t₂ := W (SimplexCategory.σ 1) (SimplexCategory.σ 0)
  have hd : ∀ (d : Fin 3) (θ η : ⦋2⦌ ⟶ ⦋1⦌) (θ' η' : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.δ d ≫ θ = θ' → SimplexCategory.δ d ≫ η = η' →
        (G.zeroSlice.δ d).app (op ⦋0⦌) (W θ η) = W θ' η' := by
    rintro d θ η _ _ rfl rfl
    exact hW _ θ η
  have T₁ := hoCat.homOfEdge_comp_of_triangle G t₁
    (x := objMap (evalChain i X) x) (y := objMap (evalChain i X) y)
    (z := objMap (evalChain j X) y) (hv _ _ 0) (hv _ _ 1) (hv _ _ 2)
  have T₂ := hoCat.homOfEdge_comp_of_triangle G t₂
    (x := objMap (evalChain i X) x) (y := objMap (evalChain j X) x)
    (z := objMap (evalChain j X) y) (hv _ _ 0) (hv _ _ 1) (hv _ _ 2)
  have d₁₂ := hd 2 (SimplexCategory.σ 0) (SimplexCategory.σ 1)
    (SimplexCategory.const _ _ 0) (𝟙 _) (by decide) (by decide)
  have d₁₀ := hd 0 (SimplexCategory.σ 0) (SimplexCategory.σ 1)
    (𝟙 _) (SimplexCategory.const _ _ 1) (by decide) (by decide)
  have d₁₁ := hd 1 (SimplexCategory.σ 0) (SimplexCategory.σ 1)
    (𝟙 _) (𝟙 _) (by decide) (by decide)
  have d₂₂ := hd 2 (SimplexCategory.σ 1) (SimplexCategory.σ 0)
    (𝟙 _) (SimplexCategory.const _ _ 0) (by decide) (by decide)
  have d₂₀ := hd 0 (SimplexCategory.σ 1) (SimplexCategory.σ 0)
    (SimplexCategory.const _ _ 1) (𝟙 _) (by decide) (by decide)
  have d₂₁ := hd 1 (SimplexCategory.σ 1) (SimplexCategory.σ 0)
    (𝟙 _) (𝟙 _) (by decide) (by decide)
  refine Eq.trans ?_ (Eq.trans T₁ ?_)
  · exact congrArg₂ (· ≫ ·) (hoCat.homOfEdge_congr G ((hev 0).symm.trans d₁₂.symm) _ _ _ _)
      (hoCat.homOfEdge_congr G (harrow.2.symm.trans d₁₀.symm) _ _ _ _)
  refine Eq.trans (hoCat.homOfEdge_congr G (d₁₁.trans d₂₁.symm) _ _ _ _) (T₂.symm.trans ?_)
  exact congrArg₂ (· ≫ ·) (hoCat.homOfEdge_congr G (d₂₂.trans harrow.1) _ _ _ _)
    (hoCat.homOfEdge_congr G (d₂₀.trans (hev 1)) _ _ _ _)

/-- **The arrows of a morphism.** The arrows that a morphism gives between the values of
diagrams, as a transformation of evaluations. -/
def chainArrow {i j : B} (f : i ⟶ j) :
    hoCat.map (evalChain i X) ⟶ hoCat.map (evalChain j X) where
  app p := legClass f p.as
  naturality := fun p q g => legClass_naturality hX f (x := p.as) (y := q.as) g

end HigherFusion.SplitColimits
