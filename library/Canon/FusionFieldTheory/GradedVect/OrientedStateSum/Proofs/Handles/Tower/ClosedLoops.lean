/-
The vectors of closed surfaces whose rows are compared with their values in the loops of a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedTheta
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PathTheta

/-!
# Vectors read in the loops of a hub

Let a marked map carry the object of the point of a family of closed surfaces to an object of a
hub, let readings of the arrows there be given, that of the loops through a functor to loops, and
let a homotopy move the images of the rows in the loops to the images of the values of the
colourless surfaces.  Then the rows are compared with the values along the paths of the homotopy,
so the chain of the family gives vectors, natural along paths of coloured surfaces.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.loopsTheta`: the comparison of the rows.
* `FusionFieldTheory.CosliceTwo.SquareValues.loopsVector`: the vectors.
* `FusionFieldTheory.CosliceTwo.SquareValues.isPathNatural_loopsVector`: **they are natural along
  paths.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor pairPins)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {a d : MarkedBicat h} {a' d' : MarkedBicat h'}
  (ha : F.pseudofunctor.obj a = a') (hd : F.pseudofunctor.obj d = d')

/-- A cell of a path, carried between given objects, is the cell of the image of the path. -/
theorem arrow_homMap_map {t t' : a ⟶ d} (η : t ⟶ t')
    {π : Δ[1] ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    (hη : HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow π).map (constMap _)) :
    HoPoint.arrow (hZ := h'.isPinned.segal 1) ((homMap F ha hd).map η) =
      (pathArrow (π ≫ (F.space.app (op ⦋1⦌)).app (op ⦋0⦌))).map (constMap _) := by
  subst ha hd
  refine (HoPoint.arrow_map (F.space.app (op ⦋1⦌)) η).trans ?_
  rw [hη, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]

end FusionFieldTheory.CosliceTwo.SimplexFamily

namespace FusionFieldTheory.CosliceTwo.SquareValues

open SimplexFamily

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z)}
  (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
  {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {u : X.Obj}
  (M : MarkMap hW (isMarked_cells hX)) (ha : M.pseudofunctor.obj (V.pointObj p) = pt hX u)

section Rows

variable {W W₀ : SSet.{0}} {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
  {G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : U ⟶ G}
  {c : endsDomain Z m (totalPoint Z m z) ⟶ G} {p₀ : W ⟶ W₀} {S₀ : RectangleMaps G W₀ ⦋1⦌}
  (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c p₀ S₀)

/-- The rows in the hub, as a family of pinned edges. -/
abbrev rowsImage : W₀ ⟶ ((pinned (X.cells 1)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  K.rowsMap ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx) ≫
    (M.space.app (op ⦋1⦌)).app (op ⦋0⦌)

/-- The side of the rows in the hub has its edge among the rows there. -/
theorem rowsImage_edge (c₀ : W₀ _⦋0⦌) :
    ((homMap M ha ha).obj (V.closedRowsSide hx K c₀)).edge =
      (V.rowsImage (hX := hX) hx M K).app (op ⦋0⦌) c₀ :=
  homMap_obj_edge M ha ha _

variable {C : Type*} [Category C] {D Y' : NUpleSimplicialSpace.{0} (n + 1)}
  {L : (pt hX u ⟶ pt hX u) ⥤ hoCat Y'} {T : X.homSpace u u ⟶ Y'}
  (N : arrFunctor hX u u ⋙ L ≅ hoCat.map T)
  {E₀ : (pt hX u ⟶ pt hX u) ⥤ C} {Λ' : hoCat Y' ⥤ C} (ω : E₀ ≅ L ⋙ Λ')
  {α : D ⟶ Y'} {Λ : hoCat D ⥤ C} (εz : hoCat.map α ⋙ Λ' ≅ Λ)
  {σ : W₀ ⟶ (X.homSpace u u).obj (op (zeroIndex (n + 1)))}
  (hσ : σ ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌) = V.rowsImage (hX := hX) hx M K)
  {g : W₀ ⟶ D.obj (op (zeroIndex (n + 1)))}
  (H : W₀ ⊗ Δ[1] ⟶ Y'.obj (op (zeroIndex (n + 1))))
  (hH₀ : SSet.ι₀ ≫ H = σ ≫ T.app (op (zeroIndex (n + 1))))
  (hH₁ : SSet.ι₁ ≫ H = g ≫ α.app (op (zeroIndex (n + 1))))

/-- **The comparison of the rows with the values**, along the paths of the homotopy. -/
def loopsTheta (c₀ : W₀ _⦋0⦌) :
    (homMap M ha ha ⋙ E₀).obj (V.closedRowsSide hx K c₀) ⟶
      Λ.obj (hoCat.mk (g.app (op ⦋0⦌) c₀)) :=
  ω.hom.app ((homMap M ha ha).obj (V.closedRowsSide hx K c₀)) ≫
    Λ'.map (Handles.pathTheta N hσ H hH₀ hH₁
      (fun d ↦ (homMap M ha ha).obj (V.closedRowsSide hx K d)) (V.rowsImage_edge hx M ha K) c₀) ≫
      εz.hom.app (hoCat.mk (g.app (op ⦋0⦌) c₀))

/-- The comparison is invertible. -/
theorem isIso_loopsTheta (c₀ : W₀ _⦋0⦌) :
    IsIso (V.loopsTheta hx M ha K N ω εz hσ H hH₀ hH₁ c₀) :=
  have := Handles.isIso_pathTheta N hσ H hH₀ hH₁
    (fun d ↦ (homMap M ha ha).obj (V.closedRowsSide hx K d)) (V.rowsImage_edge hx M ha K) c₀
  IsIso.comp_isIso' (Iso.isIso_hom (ω.app _))
    (IsIso.comp_isIso' inferInstance (Iso.isIso_hom (εz.app _)))

/-- **The comparison is natural along paths of objects.** -/
theorem comp_loopsTheta (d₀ d₀' : W₀ _⦋0⦌) (δ : Δ[1] ⟶ W₀)
    (u₀ : intervalVertex 0 ≫ δ = SSet.const d₀) (u₁ : intervalVertex 1 ≫ δ = SSet.const d₀')
    (η : V.closedRowsSide hx K d₀ ⟶ V.closedRowsSide hx K d₀')
    (hη : HoPoint.arrow (hZ := hW.isPinned.segal 1) η =
      (pathArrow (δ ≫ K.rowsMap ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx))).map
        (constMap _))
    (e₀ : intervalVertex 0 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀))
    (e₁ : intervalVertex 1 ≫ δ ≫ g = SSet.const (g.app (op ⦋0⦌) d₀')) :
    (homMap M ha ha ⋙ E₀).map η ≫ V.loopsTheta hx M ha K N ω εz hσ H hH₀ hH₁ d₀' =
      V.loopsTheta hx M ha K N ω εz hσ H hH₀ hH₁ d₀ ≫ Λ.map (pathHom (δ ≫ g) e₀ e₁) := by
  have hv : ∀ {v : Fin 2} {e : W₀ _⦋0⦌}, intervalVertex v ≫ δ = SSet.const e →
      intervalVertex v ≫ δ ≫ g ≫ α.app (op (zeroIndex (n + 1))) =
        SSet.const ((g ≫ α.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) e) := fun he ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans (SSet.const_comp _ _))
  have hθ := congrArg Λ'.map (Handles.comp_pathTheta N hσ H hH₀ hH₁
    (fun d ↦ (homMap M ha ha).obj (V.closedRowsSide hx K d)) (V.rowsImage_edge hx M ha K)
    d₀ d₀' δ u₀ u₁ ((homMap M ha ha).map η)
    ((arrow_homMap_map M ha ha η hη).trans
      (congrArg (fun t ↦ (pathArrow t).map (constMap _)) (Category.assoc _ _ _)))
    (hv u₀) (hv u₁))
  rw [Functor.map_comp, Functor.map_comp] at hθ
  have hω := ω.hom.naturality ((homMap M ha ha).map η)
  have hε := εz.hom.naturality (pathHom (δ ≫ g) e₀ e₁)
  have e : (hoCat.map α).map (pathHom (δ ≫ g) e₀ e₁) =
      pathHom (δ ≫ g ≫ α.app (op (zeroIndex (n + 1)))) (hv u₀) (hv u₁) :=
    map_pathHom α (δ ≫ g) e₀ e₁ _ _
  rw [Functor.comp_map, e] at hε
  exact ((CommSq.mk hω).vert_comp ((CommSq.mk hθ).vert_comp (CommSq.mk hε))).w

end Rows

section Planar

variable {Xb : Type} [TopologicalSpace Xb] {F : Xb → Type} [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) F)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) F] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) F]
  {B : Type} [TopologicalSpace B]
  {j : (closedCells 2 (n := 0) (colouredPlanar F B)).obj (op (zeroIndex 0)) ⟶
    (surfaces Z m z).obj (op ⦋1⦌)}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
  {G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : U ⟶ G}
  {c : endsDomain Z m (totalPoint Z m z) ⟶ G}
  {S₀ : RectangleMaps G ((closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0))) ⦋1⦌}
  (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c
    ((closedCellsMap 2 (planarForget F B)).app (op (zeroIndex 0))) S₀)
  {C : Type*} [Category C] {one : C} {D Y' : NUpleSimplicialSpace.{0} (n + 1)}
  {L : (pt hX u ⟶ pt hX u) ⥤ hoCat Y'} {T : X.homSpace u u ⟶ Y'}
  (N : arrFunctor hX u u ⋙ L ≅ hoCat.map T)
  {E₀ : (pt hX u ⟶ pt hX u) ⥤ C} {Λ' : hoCat Y' ⥤ C} (ω : E₀ ≅ L ⋙ Λ')
  {α : D ⟶ Y'} {Λ : hoCat D ⥤ C} (εz : hoCat.map α ⋙ Λ' ≅ Λ)
  {σ : (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)) ⟶
    (X.homSpace u u).obj (op (zeroIndex (n + 1)))}
  (hσ : σ ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌) = V.rowsImage (hX := hX) hx M K)
  (g : (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (n + 1))))
  (H : (closedCells 2 (n := 0) (planar F)).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
    Y'.obj (op (zeroIndex (n + 1))))
  (hH₀ : SSet.ι₀ ≫ H = σ ≫ T.app (op (zeroIndex (n + 1))))
  (hH₁ : SSet.ι₁ ≫ H = g ≫ α.app (op (zeroIndex (n + 1))))
  {R₀ : (pt hX u ⟶ M.pseudofunctor.obj (V.pointEnd p)) ⥤ C}
  (ν : postcomp (V.pointObj (hW := hW) p) (V.pointCircle p) ⋙ homMap M ha rfl ⋙ R₀ ⟶
    homMap M ha ha ⋙ E₀)
  (u₀ : one ⟶ (homMap M ha rfl ⋙ R₀).obj (V.pointCircle (hW := hW) p))

/-- **The vectors of coloured closed surfaces read in the loops of a hub.** -/
def loopsVector (d : ((closedCells 2 (n := 0) (colouredPlanar F B)).obj
    (op (zeroIndex 0))) _⦋0⦌) :
    one ⟶ Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) d)) :=
  V.closedVector Λ ν u₀ hj (colourlessObj B g)
    (V.closedTheta hx hj K Λ g (V.loopsTheta hx M ha K N ω εz hσ H hH₀ hH₁)) d

/-- **The vectors are natural along paths of coloured surfaces.** -/
theorem isPathNatural_loopsVector :
    IsPathNatural B g Λ
      (V.loopsVector hx M ha hj K N ω εz hσ g H hH₀ hH₁ ν u₀) :=
  V.isPathNatural_closedTheta hx Λ hj K g _ ν u₀ (V.comp_loopsTheta hx M ha K N ω εz hσ H hH₀ hH₁)

end Planar

end FusionFieldTheory.CosliceTwo.SquareValues
