/-
Composites of a horizontal arrow and a vertical one in the total simplicial space.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgeSplit
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Parts

/-!
# Vertical arrows in the total simplicial space

The vertical line maps to the total simplicial space by degeneracy in the first direction, and
every edge is a composite of an edge with degenerate vertical edge and the image of its vertical
edge.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.verticalTotal`: the vertical line in the total simplicial space.
* `FusionFieldTheory.Codiagonal.exists_triangle_of_edge`: the triangle of an edge.
* `FusionFieldTheory.Codiagonal.ofSquares_restrict`: rectangles of restricted squares.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index part corep corepMap model evalModel vertexIndex IsTarget levelMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- The map of squares to the second sides. -/
def verticalHom (n : SimplexCategory) : plane n ⟶ pairIndex ⦋0⦌ n
  | 0 => SimplexCategory.isTerminalZero.from n
  | 1 => 𝟙 n

/-- The map of squares to the second sides is natural. -/
theorem verticalHom_naturality {m n : SimplexCategory} (θ : m ⟶ n) :
    (fun _ ↦ θ : plane m ⟶ plane n) ≫ verticalHom n = verticalHom m ≫ pairHom (𝟙 ⦋0⦌) θ := by
  funext i
  fin_cases i
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · exact (Category.comp_id θ).trans (Category.id_comp θ).symm

/-- The projection of the triangle to the second sides. -/
def verticalShape (r : ℕ) (n : SimplexCategory) :
    (part (triangle r n)).toDiagram ⟶ corep (Index.mk r (pairIndex ⦋0⦌ n)) :=
  (part (triangle r n)).ι ≫ corepMap (vertexIndex r (verticalHom n))

/-- The projection is natural. -/
theorem triangleMap_verticalShape {m n : SimplexCategory} (θ : m ⟶ n) :
    triangleMap r θ ≫ verticalShape r n =
      verticalShape r m ≫ corepMap (vertexIndex r (pairHom (𝟙 ⦋0⦌) θ)) := by
  rw [verticalShape, verticalShape, ← Category.assoc, triangleMap_ι, Category.assoc, Category.assoc,
    CobordismLow.Local.corepMap_comp, CobordismLow.Local.corepMap_comp,
    CobordismLow.Local.vertexIndex_comp, CobordismLow.Local.vertexIndex_comp,
    verticalHom_naturality]

/-- A map of levels on the maps out of corepresentable diagrams. -/
theorem levMap_evalModel_inv {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    levMap C r f g ≫ (evalModel C (Index.mk r (pairIndex a b))).inv =
      (evalModel C (Index.mk r (pairIndex a' b'))).inv ≫
        Canon.mapSpace.precomp (corepMap (vertexIndex r (pairHom f g))) (model C) :=
  ((Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CobordismLow.Local.precomp_evalModel (C := C) (vertexIndex r (pairHom f g))).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _))))))

/-- The vertical line in the total simplicial space. -/
def verticalTotal (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    vertical C r ⟶ total C r where
  app n := (evalModel C (Index.mk r (pairIndex ⦋0⦌ n.unop))).inv ≫
    Canon.mapSpace.precomp (verticalShape r n.unop) (model C)
  naturality := by
    rintro ⟨n⟩ ⟨m⟩ ⟨θ⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (levMap_evalModel_inv (C := C) (r := r) (𝟙 ⦋0⦌) θ)).trans ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans (congrArg (_ ≫ ·) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      ((congrArg (Canon.mapSpace.precomp · (model C)) (triangleMap_verticalShape θ).symm).trans
        ((Canon.mapSpace.precomp_comp _ _ _).trans (congrArg (_ ≫ ·) (total_map θ).symm))))) ?_
    exact (Category.assoc _ _ _).symm

/-- The rectangles of a vertical simplex. -/
theorem verticalTotal_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (verticalTotal C r).app (op n) ≫ restrict C r f g h =
      levMap C r (SimplexCategory.isTerminalZero.from a) g := by
  have e : boxLift r f g h ≫ verticalShape r n =
      corepMap (vertexIndex r (pairHom (SimplexCategory.isTerminalZero.from a) g)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (boxLift_ι f g h)).trans ?_)
    rw [CobordismLow.Local.corepMap_comp, CobordismLow.Local.vertexIndex_comp]
    congr 2
    funext i
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact Category.comp_id g
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      (congrArg (Canon.mapSpace.precomp · (model C)) e))))).trans ?_)
  exact (congrArg (_ ≫ ·) (CobordismLow.Local.precomp_evalModel _)).trans
    (Iso.inv_hom_id_assoc _ _)

/-- The rectangles of the restriction of a square. -/
theorem ofSquares_restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    ((ofSquares C).app (r : SegalGamma)).app (op (lineFunctor.obj n)) ≫ restrict C r f g h =
      (C.obj (r : SegalGamma)).map (planeHom f g).op ≫
        (toLevels C r).app (op (pairIndex a b)) := by
  let v := vertexIndex r (planeHom f g)
  refine (Category.assoc (levelMap C (Index.mk r (plane n))) _ _).trans ((congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      (congrArg (Canon.mapSpace.precomp · (model C)) (boxLift_ι f g h)))))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CobordismLow.Local.levelMap_naturality v)).trans
      ((Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)))
  · change (C.map (𝟙 _)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))

/-- An edge is determined by its horizontal and vertical edge. -/
theorem edge_ext {E E' : ((total C r) _⦋1⦌) _⦋0⦌}
    (h : (horEdge C r).app (op ⦋0⦌) E = (horEdge C r).app (op ⦋0⦌) E')
    (h' : (verEdge C r).app (op ⦋0⦌) E = (verEdge C r).app (op ⦋0⦌) E') : E = E' :=
  eq_of_const_eq ((isPullback_edge C r).hom_ext
    ((SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (SSet.const_comp _ _).symm))
    ((SSet.const_comp _ _).trans ((congrArg SSet.const h').trans (SSet.const_comp _ _).symm)))

/-- An edge with given horizontal and vertical edge. -/
theorem exists_edge_of_sides {H : (level C r ⦋1⦌ ⦋0⦌) _⦋0⦌} {V : (level C r ⦋0⦌ ⦋1⦌) _⦋0⦌}
    (h : (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).app (op ⦋0⦌) H =
      (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) V) :
    ∃ E, (horEdge C r).app (op ⦋0⦌) E = H ∧ (verEdge C r).app (op ⦋0⦌) E = V := by
  have w := (SSet.const_comp (X := Δ[0]) H _).trans ((congrArg SSet.const h).trans
    (SSet.const_comp (X := Δ[0]) V _).symm)
  refine ⟨SSet.yonedaEquiv ((isPullback_edge C r).lift _ _ w), ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((isPullback_edge C r).lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((isPullback_edge C r).lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- Degenerating along an identity. -/
theorem levMap_self {a b : SimplexCategory} {f : a ⟶ a} (hf : f = 𝟙 a)
    (v : (level C r a b) _⦋0⦌) : (levMap C r f (𝟙 b)).app (op ⦋0⦌) v = v := by
  subst hf
  rw [levMap, pairHom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **The triangle of an edge**, on an edge with its horizontal edge and degenerate vertical one
and on the image of its vertical edge. -/
theorem exists_triangle_of_edge (E E₁ : ((total C r) _⦋1⦌) _⦋0⦌)
    (hEh : (horEdge C r).app (op ⦋0⦌) E = (horEdge C r).app (op ⦋0⦌) E₁)
    (hE₁ : (verEdge C r).app (op ⦋0⦌) E₁ =
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌)
        ((horEdge C r).app (op ⦋0⦌) E₁)) :
    ∃ S, ((total C r).δ (2 : Fin 3)).app (op ⦋0⦌) S = E₁ ∧
      ((total C r).δ (0 : Fin 3)).app (op ⦋0⦌) S =
        ((verticalTotal C r).app (op ⦋1⦌)).app (op ⦋0⦌) ((verEdge C r).app (op ⦋0⦌) E) ∧
      ((total C r).δ (1 : Fin 3)).app (op ⦋0⦌) S = E := by
  obtain ⟨S, hS₁, h₂h, h₂v, h₀h, h₀v⟩ := exists_edge_split r C E
  let V := (verEdge C r).app (op ⦋0⦌) E
  have h₀ : (horEdge C r).app (op ⦋0⦌) (((verticalTotal C r).app (op ⦋1⦌)).app (op ⦋0⦌) V) =
      (levMap C r (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) V := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (verticalTotal_restrict (C := C) (r := r)
      (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_const_zero _ _)) (op ⦋0⦌)) V).trans ?_
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.isTerminalZero.from ⦋1⦌)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
    rfl
  have h₁ : (verEdge C r).app (op ⦋0⦌) (((verticalTotal C r).app (op ⦋1⦌)).app (op ⦋0⦌) V) = V := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (verticalTotal_restrict (C := C) (r := r)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_const_last _ _)) (op ⦋0⦌)) V).trans ?_
    exact levMap_self (f := SimplexCategory.isTerminalZero.from ⦋0⦌)
      (SimplexCategory.isTerminalZero.hom_ext _ _) V
  refine ⟨S, edge_ext (h₂h.trans hEh) ?_, edge_ext (h₀h.trans h₀.symm) (h₀v.trans h₁.symm), hS₁⟩
  rw [h₂v, hE₁, hEh]

end FusionFieldTheory.Codiagonal
