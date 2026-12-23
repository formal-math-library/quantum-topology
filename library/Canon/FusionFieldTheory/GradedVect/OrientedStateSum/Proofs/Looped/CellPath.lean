/-
Cells joined by a path of cells with unit faces have conjugate classes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EdgePath
import Canon.Lemmas.FusionFieldTheory.ClosedCells.LiftFaces

/-!
# Paths of cells in the looped space

An edge of the space of cells of multi-index `(1, 1, 1)` all of whose faces in the first two
directions are those of the unit cells under it lifts to a path of closed cells. Its two ends
then have classes which the morphisms of the paths of their sources and targets conjugate; these
paths lie over the faces of the edge.

## Main results

* `FusionFieldTheory.exists_loopedHom_comp_pathHom`: the square of a path of cells.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherCat.NUpleSimplicialSpace

/-- The cell under a closed cell is natural in the last directions. -/
theorem relLooping.map_comp_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k)} (u : U ⟶ X)
      {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K'),
      (relLooping k u).map ψ.op ≫ relLooping.toCell k u K =
        relLooping.toCell k u K' ≫ X.map (loopIndexMap k ψ).op
  | 0, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, X, u, _, K', ψ =>
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _)
        (relLooping.map_comp_toCell k (relUnit u) ψ)).trans (Category.assoc _ _ _))).trans
        ((congrArg (relLooping.toCell k (relUnit u) K' ≫ ·)
          (hoPullback.map_fst _ _ _
            (X.ends.naturality (loopIndexMap k ψ).op).symm
            (((curryMap u).app (op ⦋0⦌) ⊗ₘ
              (curryMap u).app (op ⦋0⦌)).naturality (loopIndexMap k ψ).op).symm)).trans
            (Category.assoc _ _ _).symm)

end HigherCat.NUpleSimplicialSpace

namespace FusionFieldTheory

variable (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The map of multi-indices of the source or the target of an arrow of the looped space. -/
def endIndex (i : Fin 2) : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) := fun j =>
  match j with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ i

/-- The ends of a looped cell are the looped cells of its faces. -/
theorem loopedCell_end (i : Fin 2)
    (q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q) :
    ((closedCells 2 (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero (closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
        (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex i)).op).app (op ⦋0⦌) q)
        (h.map_loopIndexMap (endIndex i))) := by
  have e : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ endIndex i =
      (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0)) := funext fun j => by
    fin_cases j
    rfl
  refine Eq.trans ?_ (congrArg _ (closedCells.map_ofCell 2 (n := 1) F (endIndex i) q h))
  refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) (loopedCell F ⦋1⦌ q h))
    ((closedCells 2 (n := 1) F).map_comp (endIndex i).op (toZero _).op))
  exact congrArg (fun φ => ((closedCells 2 (n := 1) F).map (Quiver.Hom.op φ)).app (op ⦋0⦌)
    (loopedCell F ⦋1⦌ q h)) e.symm

/-- **The square of a path of cells.** Let `σ` be a path of cells of multi-index `(1, 1, 1)` from
`q` to `q'` whose faces in the first two directions are those of the unit cells under it. Then
paths `α`, `β` over the faces of `σ` in the last direction join the sources and the targets of
the closed cells on `q` and `q'`, and their morphisms conjugate the classes of these. -/
theorem exists_loopedHom_comp_pathHom
    {q q' : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (σ : (Δ[1] : SSet.{0}) ⟶
      (F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))))
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const q) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const q')
    (hσ : ∀ (L : Fin 3 → SimplexCategory)
      (φ : L ⟶ loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        σ ≫ (F.obj (1 : ℕ)).map φ.op =
          ((σ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app _) ≫
            (F.map (SegalGamma.unitHom (1 : ℕ))).app _) ≫ (F.obj (1 : ℕ)).map φ.op)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    (h' : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q')
    {x y x' y' : (closedCells 2 (n := 1) F).Obj}
    (hx : x = closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op).app (op ⦋0⦌) q)
      (h.map_loopIndexMap _))
    (hy : y = closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op).app (op ⦋0⦌) q)
      (h.map_loopIndexMap _))
    (hx' : x' = closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op).app (op ⦋0⦌) q')
      (h'.map_loopIndexMap _))
    (hy' : y' = closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op).app (op ⦋0⦌) q')
      (h'.map_loopIndexMap _))
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero y)
    (hs' : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) F).objZero x')
    (ht' : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) F).objZero y') :
    ∃ (α β : Δ[1] ⟶ (closedCells 2 (n := 1) F).obj (op (zeroIndex 1)))
      (hα₀ : intervalVertex 0 ≫ α = SSet.const x) (hα₁ : intervalVertex 1 ≫ α = SSet.const x')
      (hβ₀ : intervalVertex 0 ≫ β = SSet.const y) (hβ₁ : intervalVertex 1 ≫ β = SSet.const y'),
      α ≫ closedCells.toCell 2 (n := 1) F (zeroIndex 1) =
          σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op ∧
      β ≫ closedCells.toCell 2 (n := 1) F (zeroIndex 1) =
          σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op ∧
      (∀ hu, α = familyLift 2 F (zeroIndex 1)
        (σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op) hu) ∧
      (∀ hu, β = familyLift 2 F (zeroIndex 1)
        (σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op) hu) ∧
      loopedHom q h hs ht ≫ pathHom β hβ₀ hβ₁ = pathHom α hα₀ hα₁ ≫ loopedHom q' h' hs' ht' := by
  subst hx hy hx' hy'
  have hu : HasUnitFaceFamily 2 F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ := hσ
  let γ := familyLift 2 F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ hu
  have hγ := familyLift_comp_toCell 2 F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ hu
  have hv : ∀ (i : Fin 2) (p : ((F.obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p),
      intervalVertex i ≫ σ = SSet.const p →
        intervalVertex i ≫ γ = SSet.const (loopedCell F ⦋1⦌ p hp) := fun i p hp hi => by
    have hp' : σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = p := by
      have h2 := congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).symm.trans hi)
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact familyLift_app_vertex 2 F _ σ hu _ p hp' hp
  let Z := closedCells 2 (n := 1) F
  let a : Fin 2 → (Δ[1] ⟶ Z.obj (op (zeroIndex 1))) := fun i => γ ≫ Z.map (endIndex i).op
  have ha : ∀ (i j : Fin 2) (p : ((F.obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p),
      intervalVertex i ≫ σ = SSet.const p →
        intervalVertex i ≫ a j = SSet.const (closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
          (((F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex j)).op).app (op ⦋0⦌) p)
          (hp.map_loopIndexMap _)) := fun i j p hp hi => by
    refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.map (endIndex j).op) (hv i p hp hi)).trans (SSet.const_comp _ _))).trans ?_
    exact congrArg SSet.const (closedCells.map_ofCell 2 (n := 1) F (endIndex j) p hp)
  have hto : ∀ j, a j ≫ closedCells.toCell 2 (n := 1) F (zeroIndex 1) =
      σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex j)).op := fun j =>
    ((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
      (relLooping.map_comp_toCell 2 _ (endIndex j))).trans (Category.assoc _ _ _).symm)).trans
      (congrArg (· ≫ _) hγ)
  refine ⟨a 0, a 1, ha 0 0 q h hσ₀, ha 1 0 q' h' hσ₁, ha 0 1 q h hσ₀, ha 1 1 q' h' hσ₁,
    hto 0, hto 1, familyLift_map hu (endIndex 0), familyLift_map hu (endIndex 1), ?_⟩
  exact homOfEdge_comp_pathHom (X := Z) γ (hv 0 q h hσ₀) (hv 1 q' h' hσ₁) (a 0) (a 1) _ _ _ _
    (endPath F γ 0) (endPath F γ 1) hs ht hs' ht'
where
  /-- The source and the target of a path of arrows factor through the objects. -/
  endPath (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
      (γ : (Δ[1] : SSet.{0}) ⟶ (closedCells 2 (n := 1) F).zeroSlice _⦋1⦌) (i : Fin 2) :
      γ ≫ (closedCells 2 (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        (γ ≫ (closedCells 2 (n := 1) F).map (endIndex i).op) ≫
          (closedCells 2 (n := 1) F).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op := by
    refine Eq.trans ?_ ((congrArg (γ ≫ ·)
      ((closedCells 2 (n := 1) F).map_comp _ _)).trans (Category.assoc γ _ _).symm)
    refine congrArg (γ ≫ ·) (congrArg (fun φ => (closedCells 2 (n := 1) F).map (Quiver.Hom.op φ))
      (?_ : (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0)) = toZero _ ≫ endIndex i))
    funext j
    fin_cases j
    rfl

end FusionFieldTheory
