/-
The looped space of a source of field theories: unit objects, edges and composites of closed
2-cells.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Closed cells of dimension two as the objects and arrows of a category

The closed cells of dimension two of a functor `F` out of Segal's category to 3-uple simplicial
spaces form a 1-uple simplicial space, whose homotopy category is, for bordisms, the category of
closed surfaces and of bordisms between them.  A cell of multi-index `(1, 1, K)` with unit faces
in the first two directions gives a cell of it, naturally in `K`; so a cell of multi-index
`(1, 1, 2)` composes, in the homotopy category, the classes of its faces.

## Main definitions and results

* `FusionFieldTheory.loopedUnit`: the unit object.
* `FusionFieldTheory.loopedCell`: the cell given by a cell with unit faces, natural in `K`
  (`FusionFieldTheory.loopedCell_map`).
* `FusionFieldTheory.loopedHom`, `FusionFieldTheory.loopedHom_comp`: the classes of cells of
  multi-index `(1, 1, 1)`, and their composite given by a cell of multi-index `(1, 1, 2)`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- Cells with the same faces have images with the same faces under the maps in the last
directions. -/
theorem HaveSameFaces.map_loopIndexMap {k n : ℕ} {X : NUpleSimplicialSpace.{w} (n + k)}
    {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K')
    {p q : (X.obj (op (loopIndex k K'))) _⦋0⦌} (h : HaveSameFaces k X K' p q) :
    HaveSameFaces k X K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
      ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) q) := by
  intro L φ i hi hφ
  have e : ∀ t, (X.map φ.op).app (op ⦋0⦌) ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) t) =
      (X.map (φ ≫ loopIndexMap k ψ).op).app (op ⦋0⦌) t := fun t =>
    (congrArg (fun s => s.app (op ⦋0⦌) t) (X.map_comp (loopIndexMap k ψ).op φ.op)).symm
  rw [e, e]
  exact h L _ i hi fun a b => congrArg (loopIndexMap k ψ i).toOrderHom (hφ a b)

/-- A structure map of the arrows with both ends in the source sends the vertex of an arrow and
two objects, with constant paths, to the vertex of their images. -/
theorem relHom.map_app_vertex {m : ℕ} {U X : NUpleSimplicialSpace.{w} (m + 1)} (u : U ⟶ X)
    {L L' : Fin m → SimplexCategory} (φ : L ⟶ L') (p : ((X.curry _⦋1⦌).obj (op L')) _⦋0⦌)
    (y : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj (op L')) _⦋0⦌)
    (h : (X.ends.app (op L')).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L')).app (op ⦋0⦌) y)
    {p' : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌}
    {y' : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj (op L)) _⦋0⦌}
    (hp : ((X.curry _⦋1⦌).map φ.op).app (op ⦋0⦌) p = p')
    (hy : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map φ.op).app (op ⦋0⦌) y = y')
    (h' : (X.ends.app (op L)).app (op ⦋0⦌) p' =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌) y') :
    ((relHom u).map φ.op).app (op ⦋0⦌) (hoPullback.vertex p y h) = hoPullback.vertex p' y' h' :=
  hoPullbackFunctor.map_app_vertex φ.op p y h hp hy h'

/-- The closed cell with constant paths on a cell is natural in the last directions. -/
theorem relLooping.map_ofParallel :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k)} (u : U ⟶ X)
      {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K') (p : (X.obj (op (loopIndex k K'))) _⦋0⦌)
      (e : (U.obj (op (loopIndex k K'))) _⦋0⦌)
      (h : HaveSameFaces k X K' p ((u.app (op (loopIndex k K'))).app (op ⦋0⦌) e))
      (h' : HaveSameFaces k X K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
        ((u.app (op (loopIndex k K))).app (op ⦋0⦌)
          ((U.map (loopIndexMap k ψ).op).app (op ⦋0⦌) e))),
      ((relLooping k u).map ψ.op).app (op ⦋0⦌) (relLooping.ofParallel k u K' p e h) =
        relLooping.ofParallel k u K ((X.map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
          ((U.map (loopIndexMap k ψ).op).app (op ⦋0⦌) e) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, X, u, K, K', ψ, p, e, h, h' => by
      have hx : ((X.curry _⦋1⦌).map (loopIndexMap k ψ).op).app (op ⦋0⦌) p =
          (X.map (loopIndexMap (k + 1) ψ).op).app (op ⦋0⦌) p :=
        rfl
      have hy : ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
          ((U.ends.app (op (loopIndex k K'))).app (op ⦋0⦌) e) =
          (U.ends.app (op (loopIndex k K))).app (op ⦋0⦌)
            ((U.map (loopIndexMap (k + 1) ψ).op).app (op ⦋0⦌) e) :=
        (congrArg (fun t => t.app (op ⦋0⦌) e) (U.ends.naturality (loopIndexMap k ψ).op)).symm
      have hv : ((relHom u).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
          (hoPullback.vertex p ((U.ends.app (op (loopIndex k K'))).app (op ⦋0⦌) e)
            (h.ends_app_eq_tensorHom u)) =
          hoPullback.vertex ((X.map (loopIndexMap (k + 1) ψ).op).app (op ⦋0⦌) p)
            ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌)
              ((U.map (loopIndexMap (k + 1) ψ).op).app (op ⦋0⦌) e))
            (h'.ends_app_eq_tensorHom u) :=
        relHom.map_app_vertex u (loopIndexMap k ψ) p
          ((U.ends.app (op (loopIndex k K'))).app (op ⦋0⦌) e) (h.ends_app_eq_tensorHom u) hx hy
          (h'.ends_app_eq_tensorHom u)
      have h₁ : ((relHom u).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
          (((relUnit u).app (op (loopIndex k K'))).app (op ⦋0⦌) e) =
          ((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌)
            (((U.curry _⦋1⦌).map (loopIndexMap k ψ).op).app (op ⦋0⦌) e) :=
        (congrArg (fun t => t.app (op ⦋0⦌) e) ((relUnit u).naturality (loopIndexMap k ψ).op)).symm
      have h₂ : HaveSameFaces k (relHom u) K
          (((relHom u).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
            (hoPullback.vertex p ((U.ends.app (op (loopIndex k K'))).app (op ⦋0⦌) e)
              (h.ends_app_eq_tensorHom u)))
          (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌)
            (((U.curry _⦋1⦌).map (loopIndexMap k ψ).op).app (op ⦋0⦌) e)) := by
        rw [← h₁]
        exact (h.relHom u).map_loopIndexMap ψ
      exact (relLooping.map_ofParallel k (relUnit u) ψ _ e (h.relHom u) h₂).trans
        (relLooping.ofParallel_congr k (relUnit u) K h₂ hv rfl)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The image of a cell with unit faces under a map in the last directions has unit faces. -/
theorem closedCells.HasUnitFaces.map_loopIndexMap {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k)} {K K' : Fin n → SimplexCategory}
    (ψ : K ⟶ K') {p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌}
    (h : closedCells.HasUnitFaces k A K' p) :
    closedCells.HasUnitFaces k A K
      (((A.obj (1 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌) p) := by
  refine closedCells.hasUnitFaces_of_haveSameFaces k A K _
    (((A.obj (0 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
      (closedCells.unitCell A (loopIndex k K') p)) ?_
  have e : ∀ t, ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op ⦋0⦌)
      (((A.obj (0 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌) t) =
      ((A.obj (1 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌)
        (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K'))).app (op ⦋0⦌) t) :=
    fun t => congrArg (fun s => s.app (op ⦋0⦌) t)
      ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (loopIndexMap k ψ).op)
  rw [e]
  exact NUpleSimplicialSpace.HaveSameFaces.map_loopIndexMap ψ h

/-- The closed cell on a cell with unit faces is natural in the last directions. -/
theorem closedCells.map_ofCell (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k))
    {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K')
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K'))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k A K' p) :
    ((closedCells k A).map ψ.op).app (op ⦋0⦌) (closedCells.ofCell k A K' p h) =
      closedCells.ofCell k A K (((A.obj (1 : ℕ)).map (loopIndexMap k ψ).op).app (op ⦋0⦌) p)
        (h.map_loopIndexMap ψ) := by
  have h' := (h.map_loopIndexMap ψ)
  unfold closedCells.HasUnitFaces at h'
  rw [closedCells.ofCell_eq_ofParallel]
  refine (relLooping.map_ofParallel k _ ψ p _ h ?_).trans
    (closedCells.ofParallel_eq_ofCell k A K _ _ ?_)
  all_goals
    rw [← closedCells.unitCell_map]
    exact h'

end HigherCat

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace

variable (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)

/-- The unit object of the closed cells of dimension two, given by an object of the unit
part. -/
noncomputable def loopedUnit (e₀ : (F.obj (0 : ℕ)).Obj) : (closedCells 2 (n := 1) F).Obj :=
  objMap (closedCells.ofLoop 2 (n := 1) F e₀) (iteratedLooping.base 2 (n := 1) _ _)

/-- The cell of the closed cells of dimension two given by a cell of multi-index `(1, 1, K)` with
unit faces in the first two directions. -/
noncomputable def loopedCell (K : SimplexCategory)
    (q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (K, zeroIndex 0)) q) :
    ((closedCells 2 (n := 1) F).zeroSlice.obj (op K)) _⦋0⦌ :=
  closedCells.ofCell 2 (n := 1) F ((consFunctor 0).obj (K, zeroIndex 0)) q h

/-- The map of multi-indices `(1, 1, K)` given by a map in the last direction. -/
def loopedMap {K K' : SimplexCategory} (f : K ⟶ K') :
    loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0)) ⟶
      loopIndex 2 ((consFunctor 0).obj (K', zeroIndex 0)) :=
  loopIndexMap 2 ((consFunctor 0).map
    ((f, 𝟙 (zeroIndex 0)) : ((K, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
      (K', zeroIndex 0)))

/-- The cell given by a cell with unit faces is natural in the last direction. -/
theorem loopedCell_map {K K' : SimplexCategory} (f : K ⟶ K')
    (q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (K', zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (K', zeroIndex 0)) q) :
    ((closedCells 2 (n := 1) F).zeroSlice.map f.op).app (op ⦋0⦌) (loopedCell F K' q h) =
      loopedCell F K (((F.obj (1 : ℕ)).map (loopedMap f).op).app (op ⦋0⦌) q)
        (h.map_loopIndexMap _) :=
  closedCells.map_ofCell 2 (n := 1) F _ q h

/-- The cells given by equal cells with unit faces are equal. -/
theorem loopedCell_congr {K : SimplexCategory}
    {q q' : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (K, zeroIndex 0))))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (K, zeroIndex 0)) q)
    (hq : q = q') : loopedCell F K q h = loopedCell F K q' (hq ▸ h) := by
  subst hq
  rfl

variable {F}

/-- The morphism of the homotopy category given by a cell of multi-index `(1, 1, 1)` with unit
faces in the first two directions, between given objects. -/
noncomputable def loopedHom {x y : (closedCells 2 (n := 1) F).Obj}
    (q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero y) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homOfEdge (loopedCell F ⦋1⦌ q h) hs ht

/-- A cell of multi-index `(1, 1, 2)` with unit faces composes the classes of its faces. -/
theorem loopedHom_comp
    {t : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t)
    {x y z : (closedCells 2 (n := 1) F).Obj}
    (hx : triangleVertex (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋2⦌ t h) 0 =
      (closedCells 2 (n := 1) F).objZero x)
    (hy : triangleVertex (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋2⦌ t h) 1 =
      (closedCells 2 (n := 1) F).objZero y)
    (hz : triangleVertex (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋2⦌ t h) 2 =
      (closedCells 2 (n := 1) F).objZero z)
    {q₀ q₁ q₂ :
      ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (e₀ : ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ 0)).op).app (op ⦋0⦌) t = q₀)
    (e₁ : ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ 1)).op).app (op ⦋0⦌) t = q₁)
    (e₂ : ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ 2)).op).app (op ⦋0⦌) t = q₂)
    (h₀ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q₀)
    (h₁ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q₁)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q₂)
    (hs₀ : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₀ h₀) =
      (closedCells 2 (n := 1) F).objZero y)
    (ht₀ : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₀ h₀) =
      (closedCells 2 (n := 1) F).objZero z)
    (hs₁ : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₁ h₁) =
      (closedCells 2 (n := 1) F).objZero x)
    (ht₁ : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₁ h₁) =
      (closedCells 2 (n := 1) F).objZero z)
    (hs₂ : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₂ h₂) =
      (closedCells 2 (n := 1) F).objZero x)
    (ht₂ : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q₂ h₂) =
      (closedCells 2 (n := 1) F).objZero y) :
    loopedHom q₂ h₂ hs₂ ht₂ ≫ loopedHom q₀ h₀ hs₀ ht₀ = loopedHom q₁ h₁ hs₁ ht₁ := by
  subst e₀ e₁ e₂
  have k := hoCat.homOfEdge_comp_of_triangle (closedCells 2 (n := 1) F)
    (loopedCell F ⦋2⦌ t h) hx hy hz
  exact ((congrArg₂ (· ≫ ·)
    (hoCat.homOfEdge_congr _ (loopedCell_map F (SimplexCategory.δ 2) t h).symm _ _ _ _)
    (hoCat.homOfEdge_congr _ (loopedCell_map F (SimplexCategory.δ 0) t h).symm _ _ _ _)).trans
    k).trans (hoCat.homOfEdge_congr _ (loopedCell_map F (SimplexCategory.δ 1) t h) _ _ _ _)

end FusionFieldTheory
