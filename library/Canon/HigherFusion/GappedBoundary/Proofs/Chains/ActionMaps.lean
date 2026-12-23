/-
The maps of spaces of witnesses that underlie the action of the loops at the target of an arrow.
-/
import Canon.HigherFusion.Condensation.Proofs.Calculus.Degeneracy
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# Witnesses at the target of an arrow

For objects `u` and `x`, the witnesses of composites of an arrow from `u` to `x` with one or two
arrows from `x` to itself are related to the chains of endomorphisms of `x` by the edges and the
last face, and the arrows map into both by degeneracies.

* `HigherFusion.targetChain`, `arrowWitness`, `arrowTriple`, `tripleLast`: the maps.
* `HigherFusion.arrowWitness_comp_second`, `tripleFace₃_comp_second` and the like: their
  compatibilities.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (u x : X.Obj)

/-- The target of an arrow, as a chain of length zero at the target. -/
def targetChain : X.homSpace u x ⟶ endChainSpace X x ⦋0⦌ :=
  hoPullbackFunctor.map (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (𝟙 _)
    (Pi.lift fun _ => snd _ _)
    (by
      refine Pi.hom_ext _ _ fun i => ?_
      fin_cases i
      simp [chainVertices])
    (by refine Pi.hom_ext _ _ fun i => ?_; simp)

/-- An arrow composed with the identity of its target. -/
def arrowWitness : X.homSpace u x ⟶ X.compSpace u x x :=
  hoPullbackFunctor.map (X.curry.σ 1) (𝟙 _) (lift (fst _ _) (lift (snd _ _) (snd _ _)))
    (by
      ext : 1
      · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]; rfl
      · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- An arrow composed with two identities of its target. -/
def arrowTriple : X.homSpace u x ⟶ X.tripleSpace u x x x :=
  hoPullbackFunctor.map
    (X.curry.map (SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)).op) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _) (lift (snd _ _) (snd _ _))))
    (by
      ext : 1
      · simp [vertices₃, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]; rfl
      · ext : 1
        · simp [vertices₃, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]; rfl
        · ext : 1 <;> simp [vertices₃, ← Functor.map_comp, ← op_comp,
            SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1
        · simp
        · ext : 1 <;> simp)

/-- The last face of a triple, as a chain of two endomorphisms of the target. -/
def tripleLast : X.tripleSpace u x x x ⟶ endChainSpace X x ⦋2⦌ :=
  hoPullbackFunctor.map (X.curry.δ 0) (𝟙 _)
    (Pi.lift ![snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _ ≫ snd _ _])
    (by
      refine Pi.hom_ext _ _ fun i => ?_
      fin_cases i <;> simp [vertices₃, chainVertices, SimplicialObject.δ, ← Functor.map_comp,
        ← op_comp, SimplexCategory.const_comp] <;> rfl)
    (by refine Pi.hom_ext _ _ fun i => ?_; fin_cases i <;> simp)

theorem arrowWitness_comp_first : arrowWitness u x ≫ X.compFirst u x x = 𝟙 _ := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Condensation.hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) ?_)
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    rw [← X.curry.map_id]
    congr 1
    rw [← op_id]
    congr 1
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem arrowWitness_comp_composite : arrowWitness u x ≫ X.compComposite u x x = 𝟙 _ := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Condensation.hoPullbackFunctor_map_eq_id _ _ ?_ (Category.comp_id _) ?_)
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    rw [← X.curry.map_id]
    congr 1
    rw [← op_id]
    congr 1
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem arrowWitness_comp_second : arrowWitness u x ≫ X.compSecond u x x =
    targetChain u x ≫ chainEdge x (SimplexCategory.σ (0 : Fin 1)) := by
  rw [chainEdge]
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (targetChain u x ≫ ·)
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _)).symm
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, Category.comp_id, ← Functor.map_comp,
      ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem tripleFace₃_comp_second : X.tripleFace₃ u x x x ≫ X.compSecond u x x =
    tripleLast u x ≫ chainEdge x (SimplexCategory.δ (2 : Fin 3)) := by
  rw [chainEdge]
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (tripleLast u x ≫ ·)
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _)).symm
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, Category.comp_id, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp <;> rfl

theorem tripleFace₂_comp_second : X.tripleFace₂ u x x x ≫ X.compSecond u x x =
    tripleLast u x ≫ chainEdge x (SimplexCategory.δ (1 : Fin 3)) := by
  rw [chainEdge]
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (tripleLast u x ≫ ·)
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _)).symm
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, Category.comp_id, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp <;> rfl

theorem tripleFace₁_comp_second : X.tripleFace₁ u x x x ≫ X.compSecond u x x =
    tripleLast u x ≫ chainEdge x (SimplexCategory.δ (0 : Fin 3)) := by
  rw [chainEdge]
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (tripleLast u x ≫ ·)
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _)).symm
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, Category.comp_id, ← Functor.map_comp, ← op_comp]
    congr 2
  · ext : 1 <;> simp <;> rfl

theorem arrowTriple_comp_face₃ :
    arrowTriple u x ≫ X.tripleFace₃ u x x x = arrowWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _) ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem arrowTriple_comp_face₂ :
    arrowTriple u x ≫ X.tripleFace₂ u x x x = arrowWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _) ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem arrowTriple_comp_face₁ :
    arrowTriple u x ≫ X.tripleFace₁ u x x x = arrowWitness u x := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _) ?_
  · simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem arrowTriple_comp_last : arrowTriple u x ≫ tripleLast u x =
    targetChain u x ≫ endChainsMap x (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp

end HigherFusion
