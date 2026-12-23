/-
Fixed points of a group times a discrete group from maps out of the nerve.
-/
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Homotopy fixed points with colours in a discrete group

A simplex of the universal space of `A × G`, for a discrete group `G`, has a colour at each of its
vertices, and up to translation these colours are a simplex of the nerve of `G`. So a map from the
nerve of `G` to the homotopy fixed points of `A` gives a homotopy fixed point of `A × G`, acting
through the projection to `A`, with the same underlying point at the vertex of the nerve; the
same holds for families of such maps.

## Main definitions and results

* `HigherCat.colouredFixedPoints`, `HigherCat.colouredFixedPoint`: **fixed points with colours.**
* `HigherCat.colouredFixedPoints_mapFixedPoints`: they are natural in equivariant maps.
* `HigherCat.colouredFixedPoints_snd`: a family constant on the nerve gives fixed points pulled
  back along the projection.
* `HigherCat.colouredFixedPointsEdge`: homotopic maps give fixed points joined by an edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

open HigherBord
open homotopyFixedPoints (universalSpace)

variable {A G : Type} [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The simplices of the nerve of `G` under those of the universal space of `A × G`: the arrow
between two vertices compares their colours. -/
def colourMap :
    universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}) ⟶
      nerve (SingleObj G) where
  app c := ↾fun p =>
    { obj := fun _ => SingleObj.star G
      map := fun {i j} _ =>
        (((p j).1 (ExtSimplex.vertex j)).2)⁻¹ * ((p i).1 (ExtSimplex.vertex i)).2
      map_id := fun i => inv_mul_cancel _
      map_comp := fun _ _ => by simp [SingleObj.comp_as_mul, mul_assoc] }
  naturality c d θ := by
    ext p
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change ((p (θ.unop.toOrderHom j)).1
        (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.vertex j))).2⁻¹
        * ((p (θ.unop.toOrderHom i)).1
          (ExtSimplex.map θ.unop.toOrderHom (ExtSimplex.vertex i))).2 =
      ((p (θ.unop.toOrderHom j)).1 (ExtSimplex.vertex (θ.unop.toOrderHom j))).2⁻¹ *
        ((p (θ.unop.toOrderHom i)).1 (ExtSimplex.vertex (θ.unop.toOrderHom i))).2
    rw [ExtSimplex.map_vertex, ExtSimplex.map_vertex]

/-- Translation does not change the simplex of colours. -/
theorem colourMap_smulApp [DiscreteTopology G] {c : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}).obj c)
    (p : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G))).obj c) :
    colourMap.app c (smulApp _ _ g p) = colourMap.app c p := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change ((g.1 (ExtSimplex.vertex j)).2 * ((p j).1 (ExtSimplex.vertex j)).2)⁻¹ *
      ((g.1 (ExtSimplex.vertex i)).2 * ((p i).1 (ExtSimplex.vertex i)).2) =
    ((p j).1 (ExtSimplex.vertex j)).2⁻¹ * ((p i).1 (ExtSimplex.vertex i)).2
  rw [show (g.1 (ExtSimplex.vertex i)).2 = (g.1 (ExtSimplex.vertex j)).2 from
    ExtSimplex.apply_eq_of_discrete (ContinuousMap.snd.comp (show C(_, A × G) from g)) _ _,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The projection of the universal space of `A × G` to that of `A`. -/
def colourProjection :
    universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}) ⟶
      universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) where
  app c := ↾fun p i => (extSing.map ContinuousMap.fst).app c (p i)
  naturality _ _ _ := rfl

variable [DiscreteTopology G] {Y Y' L : SSet.{0}}
  [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y]
  [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y']

/-- **Fixed points with colours.** For a discrete group `G`, a family over `L` of maps from the
nerve of `G` to the homotopy fixed points of `A` gives a family of homotopy fixed points of
`A × G`, acting through the projection. -/
def colouredFixedPoints (H : nerve (SingleObj G) ⊗ L ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    L ⟶ homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}) Y :=
  letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
  { app := fun n => ↾fun l =>
      ⟨{ app := fun c b => ↾fun p =>
          (H.app c (colourMap.app c p, L.map b l)).1.app c (𝟙 c) (colourProjection.app c p)
         naturality := fun {c d} θ b => by
          ext p
          refine Eq.trans ?_ (ihom_app_map_id (H.app c (colourMap.app c p, L.map b l)).1 θ
            (colourProjection.app c p))
          refine Eq.trans ?_ (congrArg (fun t => (H.app c (colourMap.app c p, L.map b l)).1.app d t
            ((universalSpace _).map θ (colourProjection.app c p))) (Category.comp_id θ))
          exact congrArg₂ (fun q r => q.1.app d (𝟙 d) r)
            ((congrArg₂ (fun x y => H.app d ((x, y) : (nerve (SingleObj G) ⊗ L).obj d))
              (congrArg (fun f => f p) (colourMap.naturality θ))
              (Functor.map_comp_apply L b θ l)).trans
              (congrArg (fun f => f (colourMap.app c p, L.map b l)) (H.naturality θ)))
            (congrArg (fun f => f p) (colourProjection.naturality θ)) },
        fun c b g p =>
          (congrArg (fun q => (H.app c (q, L.map b l)).1.app c (𝟙 c) _)
            (colourMap_smulApp g p)).trans
            ((H.app c (colourMap.app c p, L.map b l)).2 c (𝟙 c)
              ((extSing.map ContinuousMap.fst).app c g) (colourProjection.app c p))⟩
    naturality := fun n m θ => by
      ext l
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext p
      exact congrArg (fun t => (H.app c (colourMap.app c p, t)).1.app c (𝟙 c) _)
        (Functor.map_comp_apply L θ b l).symm }

/-- The underlying point at a simplex is that of the map at the vertex of the nerve. -/
theorem colouredFixedPoints_forget (H : nerve (SingleObj G) ⊗ L ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y)
    (v : (nerve (SingleObj G)) _⦋0⦌) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    colouredFixedPoints H ≫ homotopyFixedPoints.forget _ Y =
      lift (SSet.const v) (𝟙 L) ≫ H ≫ homotopyFixedPoints.forget _ Y := by
  let _ := extSing.compHom (ContinuousMonoidHom.fst A G) Y
  ext n l
  refine (homotopyFixedPoints.forget_app_apply _ Y n _).trans
    (Eq.trans ?_ (homotopyFixedPoints.forget_app_apply _ Y n _).symm)
  refine congrArg (fun q => (H.app n q).1.app n (𝟙 n) _) (Prod.ext ?_ ?_)
  · refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have e : v.map (𝟙 (0 : Fin 1)) = 𝟙 _ := v.map_id _
    exact (inv_mul_cancel _).trans e.symm
  · exact Functor.map_id_apply L n l

/-- Fixed points with colours are natural in equivariant maps. -/
theorem colouredFixedPoints_mapFixedPoints (H : nerve (SingleObj G) ⊗ L ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y)
    (f : Y ⟶ Y') [IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) f]
    (n : SimplexCategoryᵒᵖ) (l : L.obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (p : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0})).obj c) :
    ((colouredFixedPoints (H ≫ FusionFieldTheory.mapFixedPoints f)).app n l).1.app c b p =
      f.app c (((colouredFixedPoints H).app n l).1.app c b p) :=
  rfl

/-- A family constant on the nerve gives the fixed points pulled back along the projection. -/
theorem colouredFixedPoints_snd
    (B : L ⟶ homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y)
    (n : SimplexCategoryᵒᵖ) (l : L.obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (p : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0})).obj c) :
    ((colouredFixedPoints (snd (nerve (SingleObj G)) L ≫ B)).app n l).1.app c b p =
      (B.app n l).1.app c b (colourProjection.app c p) := by
  let P : SSet.{0} := universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0})
  have e : (B.app c (L.map b l)).1 = ((ihom P).obj Y).map b (B.app n l).1 :=
    congrArg Subtype.val (NatTrans.naturality_apply B b l)
  exact (congrArg (fun a : ((ihom P).obj Y).obj c => a.app c (𝟙 c) (colourProjection.app c p))
    e).trans (congrArg (fun t => (B.app n l).1.app c t _) (Category.comp_id b))

/-- The fixed point with colours of a map out of the nerve. -/
def colouredFixedPoint (H : nerve (SingleObj G) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (A × G) : SSet.{0}) Y) _⦋0⦌ :=
  (colouredFixedPoints (fst _ (Δ[0] : SSet.{0}) ≫ H)).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- Its underlying point is that of the map at the vertex of the nerve. -/
theorem colouredFixedPoint_forget (H : nerve (SingleObj G) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y)
    (v : (nerve (SingleObj G)) _⦋0⦌) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    (homotopyFixedPoints.forget _ Y).app (op ⦋0⦌) (colouredFixedPoint H) =
      (homotopyFixedPoints.forget _ Y).app (op ⦋0⦌) (H.app (op ⦋0⦌) v) := by
  let _ := extSing.compHom (ContinuousMonoidHom.fst A G) Y
  refine (congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ Y =>
      t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (colouredFixedPoints_forget (fst _ (Δ[0] : SSet.{0}) ≫ H) v)).trans ?_
  exact congrArg (fun t => (homotopyFixedPoints.forget _ Y).app (op ⦋0⦌) (H.app (op ⦋0⦌) t))
    (ComposableArrows.ext₀ rfl)

/-- **Homotopic maps out of the nerve give fixed points with colours joined by an edge**, the
fixed points with colours of the homotopy. -/
def colouredFixedPointsEdge (K : nerve (SingleObj G) ⊗ (Δ[1] : SSet.{0}) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop A : SSet.{0}) Y) :
    letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
    SSet.Edge (colouredFixedPoint (SSet.ι₀ ≫ K)) (colouredFixedPoint (SSet.ι₁ ≫ K)) :=
  letI := extSing.compHom (ContinuousMonoidHom.fst A G) Y
  have hv : ∀ (i : Fin 2) (ι : nerve (SingleObj G) ⟶ nerve (SingleObj G) ⊗ (Δ[1] : SSet.{0})),
      (∀ (c : SimplexCategoryᵒᵖ) (x : (nerve (SingleObj G)).obj c), ι.app c x =
        (x, (Δ[1] : SSet.{0}).map (c.unop.const ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm i))) →
      (colouredFixedPoints K).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
        colouredFixedPoint (ι ≫ K) := fun i ι hι => by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine congrArg (fun q => (K.app c q).1.app c (𝟙 c) _) ((Eq.trans ?_ (hι c _).symm))
    exact congrArg (fun b' => (colourMap.app c p, (Δ[1] : SSet.{0}).map b'
        (SSet.stdSimplex.obj₀Equiv.symm i)))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  SSet.Edge.mk (SSet.yonedaEquiv (colouredFixedPoints K))
    ((NatTrans.naturality_apply (colouredFixedPoints K) _ _).symm.trans
      ((congrArg _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)).trans
        (hv 0 SSet.ι₀ fun _ _ => Prod.ext rfl rfl)))
    ((NatTrans.naturality_apply (colouredFixedPoints K) _ _).symm.trans
      ((congrArg _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)).trans
        (hv 1 SSet.ι₁ fun _ _ => Prod.ext rfl rfl)))

end HigherCat
