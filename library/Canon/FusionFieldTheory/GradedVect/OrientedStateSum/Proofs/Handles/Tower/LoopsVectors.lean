/-
The vectors read in the loops of a hub as one first vector moved by cells of long sides.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ClosedLoops

/-!
# Vectors read in the loops as one vector

Read in the loops of a hub, the vector of a coloured closed surface is one first vector, the
same for all surfaces, followed by the cell of long sides which carries the first cell to that
of the surface and its chain, and by the comparison of the rows with the values.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.loopsVector_eq`: **one vector.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor pairPins)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

open SimplexFamily

/-- A natural composite at one cell, moved back to a first one along two natural transformations. -/
theorem comp_natural_moved {𝒜 𝒬 ℬ 𝒞 : Type*} [Category 𝒜] [Category 𝒬] [Category ℬ] [Category 𝒞]
    {P : 𝒜 ⥤ 𝒬} {R : 𝒬 ⥤ 𝒞} {E : 𝒜 ⥤ 𝒞} (ν : P ⋙ R ⟶ E) {L : 𝒜 ⥤ ℬ} {Λ' : ℬ ⥤ 𝒞}
    (ω : E ≅ L ⋙ Λ') {one y : 𝒞} {c : 𝒬} (u : one ⟶ R.obj c) {S t₀ t : 𝒜} {i : c ⟶ P.obj t₀}
    {z : c ⟶ P.obj S} {φ : S ⟶ t} {η : t₀ ⟶ t} (h : i ≫ P.map η = z ≫ P.map φ)
    (θ : (L ⋙ Λ').obj t ⟶ y) :
    u ≫ R.map z ≫ ν.app S ≫ E.map φ ≫ ω.hom.app t ≫ θ =
      (u ≫ R.map i ≫ ν.app t₀ ≫ ω.hom.app t₀) ≫ Λ'.map (L.map η) ≫ θ := by
  have h₁ : R.map (P.map η) ≫ ν.app t = ν.app t₀ ≫ E.map η := ν.naturality η
  have h₂ : R.map (P.map φ) ≫ ν.app t = ν.app S ≫ E.map φ := ν.naturality φ
  have h₃ : E.map η ≫ ω.hom.app t = ω.hom.app t₀ ≫ Λ'.map (L.map η) := ω.hom.naturality η
  simp only [Category.assoc, ← reassoc_of% h₃, ← reassoc_of% h₁, ← reassoc_of% h₂,
    ← R.map_comp_assoc, h]

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z)}
  (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
  {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {u : X.Obj}
  (M : MarkMap hW (isMarked_cells hX)) (ha : M.pseudofunctor.obj (V.pointObj p) = pt hX u)
  {Xb : Type} [TopologicalSpace Xb] {F : Xb → Type} [∀ x, NormedAddCommGroup (F x)]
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

/-- **The vectors are one vector moved by cells of long sides.** See the module's doc. -/
theorem loopsVector_eq {t₀ : V.pointObj (hW := hW) p ⟶ V.pointObj p}
    (i₀ : V.pointCircle (hW := hW) p ⟶ t₀ ≫ V.pointCircle p)
    (d : ((closedCells 2 (n := 0) (colouredPlanar F B)).obj (op (zeroIndex 0))) _⦋0⦌)
    (η : t₀ ⟶ V.closedRowsSide hx K
      (((closedCellsMap 2 (planarForget F B)).app (op (zeroIndex 0))).app (op ⦋0⦌) d))
    (hη : i₀ ≫ η ▷ V.pointCircle p =
      V.closedHom hj d ≫ V.closedChain hx hj K d ▷ V.pointCircle p) :
    V.loopsVector hx M ha hj K N ω εz hσ g H hH₀ hH₁ ν u₀ d =
      (u₀ ≫ (homMap M ha rfl ⋙ R₀).map i₀ ≫ ν.app t₀ ≫
          ω.hom.app ((homMap M ha ha).obj t₀)) ≫
        Λ'.map (L.map ((homMap M ha ha).map η)) ≫
        Λ'.map (Handles.pathTheta N hσ H hH₀ hH₁
          (fun e ↦ (homMap M ha ha).obj (V.closedRowsSide hx K e)) (V.rowsImage_edge hx M ha K)
          (((closedCellsMap 2 (planarForget F B)).app (op (zeroIndex 0))).app (op ⦋0⦌) d)) ≫
        εz.hom.app _ :=
  comp_natural_moved (P := postcomp (V.pointObj (hW := hW) p) (V.pointCircle p))
    (R := homMap M ha rfl ⋙ R₀) ν (L := homMap M ha ha ⋙ L) (Λ' := Λ')
    (Functor.isoWhiskerLeft (homMap M ha ha) ω) u₀ hη _

end FusionFieldTheory.CosliceTwo.SquareValues
