/-
The comparison of the sides of closed surfaces with the values of their objects.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideFamily

/-!
# Comparisons of closed sides with values

The chain of a family of closed surfaces moves the side of each member to the side of its rows,
which depends only on the object of the member.  Read in a category and followed by a comparison
of the rows with the values of the objects, it compares the side of each member with the value of
its object, naturally along paths of members, so it gives vectors which are natural along paths.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedTheta`: the comparison.
* `FusionFieldTheory.CosliceTwo.SquareValues.isPathNatural_closedTheta`: **the vectors of this
  comparison are natural along paths.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}

/-- The mark of the object of the point. -/
theorem pointMark_eq : V.pointMark p = (V.pointObj (hW := hW) p).mark :=
  V.rectValue_congr _ rfl (SimplexCategory.isTerminalZero.hom_ext _ _)
    (SimplexCategory.isTerminalZero.hom_ext _ _) _ _

variable {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z)}
  (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))

include hx in
/-- The values at a point of the surfaces have its mark. -/
theorem markOfMap_value : markOfMap (x ≫ atChain 0 _ ≫ V.value) = V.pointMark p :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
      (V.atChain_value_app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) (op ⦋0⦌)) (markOfMap x)).trans
    ((congrArg _ hx).trans (V.valueMap_app _ _))

variable {W W₀ : SSet.{0}} {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  {G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : U ⟶ G}
  {c : endsDomain Z m (totalPoint Z m z) ⟶ G} {p₀ : W ⟶ W₀} {S₀ : RectangleMaps G W₀ ⦋1⦌}
  (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c p₀ S₀)

/-- The side of the rows, at the object of the point. -/
abbrev closedRowsSide (c₀ : W₀ _⦋0⦌) : V.pointObj (hW := hW) p ⟶ V.pointObj p :=
  K.rowsSide ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx) V.pointMark_eq c₀

/-- **The chain of a closed surface.** -/
def closedChain (d : W _⦋0⦌) :
    V.closedSide (hW := hW) hj d ⟶ V.closedRowsSide hx K (p₀.app (op ⦋0⦌) d) :=
  K.chainCell _ _ _ (V.sideMap_app hj d).symm

/-- It is invertible. -/
theorem isIso_closedChain (d : W _⦋0⦌) : IsIso (V.closedChain (hW := hW) hx hj K d) :=
  K.isIso_chainCell _ _ _ _

variable {C : Type*} [Category C] {n : ℕ} {D : NUpleSimplicialSpace.{0} (n + 1)}
  (Λ : hoCat D ⥤ C) (g : W₀ ⟶ D.obj (op (zeroIndex (n + 1))))
  {E : (V.pointObj (hW := hW) p ⟶ V.pointObj p) ⥤ C}
  (θ₀ : ∀ c₀, E.obj (V.closedRowsSide hx K c₀) ⟶ Λ.obj (hoCat.mk (g.app (op ⦋0⦌) c₀)))

/-- **The comparison of the side of a member with the value of its object.** -/
def closedTheta (d : W _⦋0⦌) :
    E.obj (V.closedSide (hW := hW) hj d) ⟶ Λ.obj (hoCat.mk ((p₀ ≫ g).app (op ⦋0⦌) d)) :=
  E.map (V.closedChain hx hj K d) ≫ θ₀ (p₀.app (op ⦋0⦌) d)

/-- It is invertible when that of the rows is. -/
theorem isIso_closedTheta (h₀ : ∀ c₀, IsIso (θ₀ c₀)) (d : W _⦋0⦌) :
    IsIso (V.closedTheta hx hj K Λ g θ₀ d) :=
  have := V.isIso_closedChain (hW := hW) hx hj K d
  @IsIso.comp_isIso _ _ _ _ _ (E.map _) _ (Functor.map_isIso E _) (h₀ _)

/-- **The comparison is natural along paths of members** when that of the rows is natural along
the paths of their objects. -/
theorem comp_closedTheta
    (hθ₀ : ∀ (d₀ d₀' : W₀ _⦋0⦌) (δ : Δ[1] ⟶ W₀) (_ : intervalVertex 0 ≫ δ = SSet.const d₀)
      (_ : intervalVertex 1 ≫ δ = SSet.const d₀')
      (η : V.closedRowsSide (hW := hW) hx K d₀ ⟶ V.closedRowsSide hx K d₀')
      (_ : HoPoint.arrow (hZ := hW.isPinned.segal 1) η =
        (pathArrow (δ ≫ K.rowsMap ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx))).map
          (constMap _))
      (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀))
      (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀')),
      E.map η ≫ θ₀ d₀' = θ₀ d₀ ≫ Λ.map (pathHom (δ ≫ g) e₀ e₁))
    {d d' : W _⦋0⦌} (δ : Δ[1] ⟶ W) (u₀ : intervalVertex 0 ≫ δ = SSet.const d)
    (u₁ : intervalVertex 1 ≫ δ = SSet.const d')
    (σ : V.closedSide (hW := hW) hj d ⟶ V.closedSide hj d')
    (hσ : HoPoint.arrow (hZ := hW.isPinned.segal 1) σ =
      (pathArrow (V.sidePath hj δ)).map (constMap _))
    (e₀ : intervalVertex 0 ≫ δ ≫ p₀ ≫ g = SSet.const ((p₀ ≫ g).app (op ⦋0⦌) d))
    (e₁ : intervalVertex 1 ≫ δ ≫ p₀ ≫ g = SSet.const ((p₀ ≫ g).app (op ⦋0⦌) d')) :
    E.map σ ≫ V.closedTheta hx hj K Λ g θ₀ d' =
      V.closedTheta hx hj K Λ g θ₀ d ≫ Λ.map (pathHom (δ ≫ p₀ ≫ g) e₀ e₁) := by
  let Q := K.rowsMap ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx)
  have hv : ∀ {v : Fin 2} {e : W _⦋0⦌}, intervalVertex v ≫ δ = SSet.const e →
      intervalVertex v ≫ δ ≫ p₀ = SSet.const (p₀.app (op ⦋0⦌) e) := fun he ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₀) he).trans (SSet.const_comp _ _))
  have hend : ∀ {v : Fin 2} {e : W _⦋0⦌}, intervalVertex v ≫ δ = SSet.const e →
      pathEnd ((δ ≫ p₀) ≫ Q) v =
        (V.closedRowsSide (hW := hW) hx K (p₀.app (op ⦋0⦌) e)).edge := fun he ↦
    pathEnd_eq_of_comp_eq ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Q) (hv he)).trans (SSet.const_comp _ _)))
  let η₀ : V.closedRowsSide (hW := hW) hx K (p₀.app (op ⦋0⦌) d) ⟶
      V.closedRowsSide hx K (p₀.app (op ⦋0⦌) d') :=
    HoPoint.pathCell (p := (V.closedRowsSide (hW := hW) hx K (p₀.app (op ⦋0⦌) d)).point)
      (q := (V.closedRowsSide (hW := hW) hx K (p₀.app (op ⦋0⦌) d')).point) ((δ ≫ p₀) ≫ Q)
      (hend u₀) (hend u₁)
  have h₀ : HoPoint.arrow (hZ := hW.isPinned.segal 1) η₀ =
      (pathArrow ((δ ≫ p₀) ≫ Q)).map (constMap _) := HoPoint.arrow_pathCell _ _ _
  have hn := K.comp_chainCell _ _ _ u₀ u₁ (V.sideMap_app hj d).symm (V.sideMap_app hj d').symm σ
    (hσ.trans (congrArg (fun t ↦ (pathArrow t).map (constMap _)) (V.comp_sideMap hj δ).symm)) η₀ h₀
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ₀ _) ((E.map_comp _ _).symm.trans
    ((congrArg E.map hn).trans (E.map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (E.map _ ≫ ·)
    (hθ₀ _ _ (δ ≫ p₀) (hv u₀) (hv u₁) η₀ h₀ e₀ e₁)).trans (Category.assoc _ _ _).symm)

section Planar

variable {X : Type} [TopologicalSpace X] {F : X → Type} [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) F)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) F] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) F]
  {B : Type} [TopologicalSpace B]
  {j : (closedCells 2 (n := 0) (colouredPlanar F B)).obj (op (zeroIndex 0)) ⟶
    (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  {S₀ : RectangleMaps G ((closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0))) ⦋1⦌}
  (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c
    ((closedCellsMap 2 (planarForget F B)).app (op (zeroIndex 0))) S₀)
  (g : (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (n + 1))))
  (θ₀ : ∀ c₀, E.obj (V.closedRowsSide hx K c₀) ⟶ Λ.obj (hoCat.mk (g.app (op ⦋0⦌) c₀)))
  {one : C} {R : (V.pointObj (hW := hW) p ⟶ V.pointEnd p) ⥤ C}
  (ν : postcomp (V.pointObj (hW := hW) p) (V.pointCircle p) ⋙ R ⟶ E)
  (u : one ⟶ R.obj (V.pointCircle (hW := hW) p))

/-- **The vectors of closed surfaces through the chain are natural along paths.** -/
theorem isPathNatural_closedTheta
    (hθ₀ : ∀ (d₀ d₀' : ((closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0))) _⦋0⦌)
      (δ : Δ[1] ⟶ (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)))
      (_ : intervalVertex 0 ≫ δ = SSet.const d₀) (_ : intervalVertex 1 ≫ δ = SSet.const d₀')
      (η : V.closedRowsSide (hW := hW) hx K d₀ ⟶ V.closedRowsSide hx K d₀')
      (_ : HoPoint.arrow (hZ := hW.isPinned.segal 1) η =
        (pathArrow (δ ≫ K.rowsMap ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx))).map
          (constMap _))
      (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀))
      (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀')),
      E.map η ≫ θ₀ d₀' = θ₀ d₀ ≫ Λ.map (pathHom (δ ≫ g) e₀ e₁)) :
    IsPathNatural B g Λ
      (V.closedVector Λ ν u hj (colourlessObj B g) (V.closedTheta hx hj K Λ g θ₀)) :=
  V.isPathNatural_closedVector Λ ν u g hj _ fun _ _ δ h₀ h₁ σ hσ e₀ e₁ ↦
    V.comp_closedTheta hx hj K Λ g θ₀ hθ₀ δ h₀ h₁ σ hσ e₀ e₁

end Planar

end FusionFieldTheory.CosliceTwo.SquareValues
