/-
The values of a field theory at stabilised closed surfaces and at their paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathSquare
import Canon.Lemmas.FusionFieldTheory.ClosedCells.Truncation
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation

/-!
# Stabilised surfaces and their values

Stabilisation carries closed cells of the planar bordisms to objects of the closed cells of the
bordisms of dimension three: a closed surface to the object of its stabilisation and a family of
closed surfaces to the family of the stabilised ones.  So a field theory sends the morphism of a
path of closed surfaces to its value at the morphism of the stabilised path.

## Main definitions

* `FusionFieldTheory.Stabilise.stabiliseLevel`: stabilisation at the level of closed surfaces.
* `FusionFieldTheory.Stabilise.stabilisedCells`: stabilisation of closed cells.

## Main results

* `FusionFieldTheory.Stabilise.stabiliseLevel_app`: it is stabilisation of tuples.
* `FusionFieldTheory.Stabilise.stabilisedCells_app_ofCell`,
  `FusionFieldTheory.Stabilise.familyLift_comp_stabilisedCells`: **the values.**
* `FusionFieldTheory.Stabilise.pathHom_comp_stabilisedCells`: **the value at a path.**
-/

open Bundle CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

section MapPathHom

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (f : X ⟶ Y)

/-- A map on objects is natural in the degeneracy to the objects of the first slice. -/
theorem curryMap_app_objZero (w : X.Obj) :
    (((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) (X.objZero w) =
      Y.objZero (objMap f w) :=
  congrArg (fun t => t.app (op ⦋0⦌) w)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- A map carries a degenerate arrow with paths to the degenerate arrow with the image paths. -/
theorem objMap_homSpaceMap_degenerateArrow {x a b : X.Obj} (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero a))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero b))
    {p' q' : Δ[1] ⟶ Y.zeroSlice _⦋0⦌}
    (hp : p ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) = p')
    (hq : q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) = q')
    (hp₀' : intervalVertex 0 ≫ p' = SSet.const (Y.objZero (objMap f x)))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const (Y.objZero (objMap f a)))
    (hq₀' : intervalVertex 0 ≫ q' = SSet.const (Y.objZero (objMap f x)))
    (hq₁' : intervalVertex 1 ≫ q' = SSet.const (Y.objZero (objMap f b))) :
    objMap (homSpaceMap f a b) (degenerateArrow p q hp₀ hp₁ hq₀ hq₁) =
      degenerateArrow p' q' hp₀' hp₁' hq₀' hq₁' := by
  subst hp hq
  refine (SSet.yonedaEquiv_comp _ ((homSpaceMap f a b).app (op (zeroIndex n)))).symm.trans
    (congrArg SSet.yonedaEquiv ?_)
  dsimp only [homSpaceMap, hoPullbackFunctor.map, mapSpace.pathPoint]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ ?_ (Category.comp_id _) ?_
  · refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine Eq.trans ?_ (congrArg ((Y.zeroSlice.σ 0).app (op ⦋0⦌)) (curryMap_app_objZero f x))
    exact congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) (X.objZero x))
      ((curryMap f).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  · exact (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom (lift_map _ _ _ _))

/-- Maps of multisimplicial spaces carry the morphism of a path to that of the image path. -/
theorem map_pathHom {a b : X.Obj}
    (γ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))) (h₀ : intervalVertex 0 ≫ γ = SSet.const a)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const b)
    (g₀ : intervalVertex 0 ≫ γ ≫ f.app (op (zeroIndex (n + 1))) = SSet.const (objMap f a))
    (g₁ : intervalVertex 1 ≫ γ ≫ f.app (op (zeroIndex (n + 1))) = SSet.const (objMap f b)) :
    (hoCat.map f).map (pathHom γ h₀ h₁) = pathHom (γ ≫ f.app (op (zeroIndex (n + 1)))) g₀ g₁ :=
  (hoCat.map_map_homMk f _).trans (congrArg hoCat.homMk (objMap_homSpaceMap_degenerateArrow f
    _ _ _ _ _ _ ((SSet.const_comp _ _).trans (congrArg SSet.const (curryMap_app_objZero f a)))
    ((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (f.naturality _)).trans
      (Category.assoc _ _ _).symm)) _ _ _ _))

end MapPathHom

/-- A map of diagrams carries a family with unit faces to one. -/
theorem HasUnitFaceFamily.map {W : SSet.{0}} {k n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + k)} {K : Fin n → SimplexCategory}
    {γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))} (h : HasUnitFaceFamily k A K γ)
    (α : A ⟶ A') : HasUnitFaceFamily k A' K (γ ≫ (α.app (1 : ℕ)).app (op (loopIndex k K))) := by
  have hε : (γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
      (α.app (0 : ℕ)).app (op (loopIndex k K)) =
      (γ ≫ (α.app (1 : ℕ)).app (op (loopIndex k K))) ≫
        (A'.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K)) :=
    (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (congrArg (fun t => t.app (op (loopIndex k K)))
      (α.naturality (SegalGamma.zeroHom (1 : ℕ))))).trans (Category.assoc _ _ _).symm)
  unfold HasUnitFaceFamily
  rw [← hε]
  exact HasFaceFamily.map h (α.app (0 : ℕ)) (α.app (1 : ℕ)) (α.naturality _)

namespace Stabilise

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΦ : IsStabilisingIso Φ)

/-- Stabilisation at the level of closed surfaces. -/
def stabiliseLevel :
    ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))) ⟶
      ((oriented E').obj (1 : ℕ)).obj (op surfaceLevel) :=
  ((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app (op (loopIndex 2 (zeroIndex 0))) ≫
    ((oriented E').obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex))

/-- Tuples with equal levels and data stabilise to tuples with equal data. -/
theorem stabiliseTuple_heq {k k' : Fin 3 → ℕ} {l : ℕ} (hk : k = k')
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 (fun i => k i.castSucc) l}
    {p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 (fun i => k' i.castSucc) l}
    (h : p ≍ p') :
    stabiliseTuple (k := k) Φ hΦ p ≍ stabiliseTuple (k := k') Φ hΦ p' := by
  subst hk
  cases h
  rfl

/-- An equality of multi-indices acts as a cast. -/
theorem map_eqToHom_app_heq {n : ℕ} (Y : NUpleSimplicialSpace.{0} n)
    {K K' : (Fin n → SimplexCategory)ᵒᵖ} (e : K = K') {L : SimplexCategoryᵒᵖ}
    (x : (Y.obj K).obj L) : (Y.map (eqToHom e)).app L x ≍ x := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- A component of an equality of functors of multi-indices acts as a cast. -/
theorem map_eqToHom_natTrans_app_heq {n : ℕ} (Y : NUpleSimplicialSpace.{0} n)
    {G G' : (Fin n → SimplexCategory)ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ} (e : G = G')
    (K : (Fin n → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ} (x : (Y.obj (G.obj K)).obj L) :
    (Y.map ((eqToHom e).app K)).app L x ≍ x := by
  subst e
  rw [eqToHom_refl, NatTrans.id_app, CategoryTheory.Functor.map_id]
  rfl

/-- **Stabilisation at the level of closed surfaces is stabilisation of tuples.** -/
theorem stabiliseLevel_app {l : ℕ}
    (p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋l⦌)
    (p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 (fun i => surfaceSteps i.castSucc) l)
    (hp : p ≍ p') :
    (stabiliseLevel hΦ).app (op ⦋l⦌) p = stabiliseTuple (k := surfaceSteps) Φ hΦ p' := by
  refine eq_of_heq ?_
  change (((oriented E').obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex))).app
    (op ⦋l⦌) ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app
      (op (loopIndex 2 (zeroIndex 0)))).app (op ⦋l⦌) p) ≍ _
  refine (map_eqToHom_app_heq _ _ _).trans ?_
  refine stabiliseTuple_heq hΦ (funext fun i => congrArg SimplexCategory.len
    (congrFun appendZero_loopIndex i)) ?_
  refine HEq.trans ?_ hp
  exact map_eqToHom_natTrans_app_heq ((planar E).obj (1 : ℕ))
    (congrArg Functor.op (appendZeroFunctor_comp_initFunctor 2).symm)
    (op (loopIndex 2 (zeroIndex 0))) (L := op ⦋l⦌) p

/-- The stabilisation of a family with unit faces has unit faces. -/
theorem hasUnitFaceFamily_stabiliseLevel {W : SSet.{0}}
    {γ : W ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))}
    (h : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) γ) :
    HasUnitFaceFamily 2 (n := 1) (oriented E') (zeroIndex 1) (γ ≫ stabiliseLevel hΦ) := by
  have h' := hasUnitFaceFamily_of_truncation (oriented E') _
    (HasUnitFaceFamily.map h (stabiliseTruncated 2 2 Φ hΦ))
  exact (congrArg (HasUnitFaceFamily 2 (n := 1) (oriented E') (zeroIndex 1))
    (Category.assoc γ _ _)).mp h'

/-- The stabilisation of a vertex with unit faces has unit faces. -/
theorem hasUnitFaces_stabiliseLevel
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p) :
    closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1)
      ((stabiliseLevel hΦ).app (op ⦋0⦌) p) := by
  refine (hasUnitFaceFamily_const_iff 2 _ _ _).1 ?_
  rw [← SSet.const_comp]
  exact hasUnitFaceFamily_stabiliseLevel hΦ ((hasUnitFaceFamily_const_iff 2 _ _ p).2 hp)

/-- Stabilisation of closed cells. -/
def stabilisedCells :
    (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 1) (oriented E')).obj (op (zeroIndex 1)) :=
  (closedCellsMap 2 (n := 0) (stabiliseTruncated 2 2 Φ hΦ)).app (op (zeroIndex 0)) ≫
    truncationCells (oriented E') rfl

/-- **A family of closed surfaces goes to the family of the stabilised ones.** -/
theorem familyLift_comp_stabilisedCells {W : SSet.{0}}
    (γ : W ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (h : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) γ) :
    familyLift 2 (planar E) (zeroIndex 0) γ h ≫ stabilisedCells hΦ =
      familyLift 2 (n := 1) (oriented E') (zeroIndex 1) (γ ≫ stabiliseLevel hΦ)
        (hasUnitFaceFamily_stabiliseLevel hΦ h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (familyLift_comp_map 2 (stabiliseTruncated 2 2 Φ hΦ) (zeroIndex 0) γ h _ rfl
      (HasUnitFaceFamily.map h _))).trans ?_)
  exact familyLift_comp_truncationCells (oriented E') rfl _ _ _
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _)) _

/-- **A closed surface goes to the object of its stabilisation.** -/
theorem stabilisedCells_app_ofCell
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
    {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hpq : (stabiliseLevel hΦ).app (op ⦋0⦌) p = q)
    (hq : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) q) :
    (stabilisedCells hΦ).app (op ⦋0⦌)
        (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp) = surfaceObj q hq := by
  subst hpq
  have h := familyLift_comp_stabilisedCells hΦ (SSet.const p : Δ[0] ⟶ _)
    ((hasUnitFaceFamily_const_iff 2 _ _ p).2 hp)
  rw [familyLift_const 2 (planar E) (zeroIndex 0) p hp, SSet.const_comp] at h
  have e := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const] at e
  exact e.trans (familyLift_app_vertex 2 (oriented E') (zeroIndex 1) _ _ _ _
    ((congrArg (fun f : Δ[0] ⟶ _ => f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      (SSet.const_comp p (stabiliseLevel hΦ))).trans (const_app_vertex _ _)) hq)

/-- **The value at a path.** A map out of the closed cells of the bordisms of dimension three
carries the morphism of the stabilised path to that of the path read through the map. -/
theorem pathHom_comp_stabilisedCells {D : NUpleSimplicialSpace.{0} 1}
    (W : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (γ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (h : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) γ)
    {a b : (closedCells 2 (n := 1) (oriented E')).Obj}
    (h₀ : intervalVertex 0 ≫ familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
      (γ ≫ stabiliseLevel hΦ) (hasUnitFaceFamily_stabiliseLevel hΦ h) = SSet.const a)
    (h₁ : intervalVertex 1 ≫ familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
      (γ ≫ stabiliseLevel hΦ) (hasUnitFaceFamily_stabiliseLevel hΦ h) = SSet.const b)
    (g₀ : intervalVertex 0 ≫ familyLift 2 (planar E) (zeroIndex 0) γ h ≫
      stabilisedCells hΦ ≫ W.app (op (zeroIndex 1)) = SSet.const (objMap W a))
    (g₁ : intervalVertex 1 ≫ familyLift 2 (planar E) (zeroIndex 0) γ h ≫
      stabilisedCells hΦ ≫ W.app (op (zeroIndex 1)) = SSet.const (objMap W b)) :
    pathHom (familyLift 2 (planar E) (zeroIndex 0) γ h ≫
        stabilisedCells hΦ ≫ W.app (op (zeroIndex 1))) g₀ g₁ =
      (hoCat.map W).map (pathHom (familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
        (γ ≫ stabiliseLevel hΦ) (hasUnitFaceFamily_stabiliseLevel hΦ h)) h₀ h₁) := by
  have e : familyLift 2 (planar E) (zeroIndex 0) γ h ≫ stabilisedCells hΦ ≫
      W.app (op (zeroIndex 1)) = familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
        (γ ≫ stabiliseLevel hΦ) (hasUnitFaceFamily_stabiliseLevel hΦ h) ≫
          W.app (op (zeroIndex 1)) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (familyLift_comp_stabilisedCells hΦ γ h))
  exact (pathHom_congr e g₀ g₁).trans (map_pathHom W _ h₀ h₁ _ _).symm

end Stabilise

end FusionFieldTheory
