/-
The closed cell of dimension two on a cell, as an arrow between empty legs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ClosedThree

/-!
# Long sides of cuts as closed cells

In the arrows between the empty legs of a map of multisimplicial spaces a closed cell of dimension
two on a cell is the closed cell of dimension one on it, with the ends of the cell of the source
and constant paths.  So the long side of a triangle whose outer slices are empty, with constant
paths, is a closed cell of dimension two on the nose.

## Main results

* `FusionFieldTheory.Handles.ofParallel_one_eq_vertex`: closed cells of dimension one.
* `FusionFieldTheory.Handles.heq_ofParallel_two`: closed cells of dimension two.
* `FusionFieldTheory.Handles.heq_ofCell_two`: **the long side of a cut.**
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The cell under the unit of arrows with both ends in the source is the image of the cell. -/
theorem fst_relUnit_app {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (relUnit u).app L ≫ hoPullback.fst _ _ = ((curryMap u).app (op ⦋1⦌)).app L := by
  dsimp only [relUnit, hoPullbackFunctor.lift]
  exact hoPullback.lift_fst _

/-- The leg of the empty slices of a functor out of Segal's category determines its points. -/
theorem injective_emptyLeg {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1 + 1)}
    (L : Fin n → SimplexCategory) :
    Function.Injective ((((curryMap (relUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).app
      (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)) := by
  intro v v' h
  have hv := fun z => congrArg (fun f => f.app (op ⦋0⦌) z)
    (fst_relUnit_app (A.map (SegalGamma.unitHom (1 : ℕ)))
      (op ((consFunctor n).obj (⦋0⦌, L))))
  have h' := congrArg ((hoPullback.fst
    ((A.obj (1 : ℕ)).ends.app (op ((consFunctor n).obj (⦋0⦌, L))))
    (((curryMap (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌) ⊗ₘ
      (curryMap (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).app
        (op ((consFunctor n).obj (⦋0⦌, L))))).app (op ⦋0⦌)) h
  exact (closedCells.unitCell_unit A _ v).symm.trans ((congrArg (closedCells.unitCell A _)
    ((hv v).symm.trans (h'.trans (hv v')))).trans (closedCells.unitCell_unit A _ v'))

/-- An arrow with the ends of an arrow of the source is a vertex with constant paths. -/
theorem heq_relVertex {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (e : ((U.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (h : (X.ends.app (op K)).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
        ((U.ends.app (op K)).app (op ⦋0⦌) e)) :
    HEq (relVertex u K p e h)
      (hoPullback.vertex (f := X.ends.app (op K))
        (g := ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op K))
        p ((U.ends.app (op K)).app (op ⦋0⦌) e) h) :=
  HEq.rfl

/-- The ends of a cell with the faces of the image of a cell of the source, in dimension one. -/
theorem ends_app_eq_tensorHom_one {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    {K : Fin n → SimplexCategory} {p : (X.obj (op (loopIndex 1 K))) _⦋0⦌}
    {e : (U.obj (op (loopIndex 1 K))) _⦋0⦌}
    (h : HaveSameFaces 1 X K p ((u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e)) :
    (X.ends.app (op (loopIndex 0 K))).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex 0 K))).app
        (op ⦋0⦌) ((U.ends.app (op (loopIndex 0 K))).app (op ⦋0⦌) e) :=
  HaveSameFaces.ends_app_eq_tensorHom (n := n) (k := 0) (K := K) u h

/-- The closed cell of dimension one on a cell is the cell with the ends of the cell of the source
and constant paths. -/
theorem ofParallel_one_eq_vertex {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex 1 K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 K))) _⦋0⦌)
    (h : HaveSameFaces 1 X K p ((u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e)) :
    relLooping.ofParallel 1 (n := n) u K p e h =
      relVertex u (loopIndex 0 K) p e
        (ends_app_eq_tensorHom_one u h) :=
  (@ofParallel_step 0 n U X u K p e h).elim fun _ e₀ =>
    e₀.trans (relLooping.ofParallel_zero (n := n) _ _ _ _ _)

/-- The closed cell of dimension one on a cell is heterogeneously equal to the cell with the ends
of the cell of the source. -/
theorem heq_ofParallel_one {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex 1 K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 K))) _⦋0⦌)
    (h : HaveSameFaces 1 X K p ((u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel 1 (n := n) u K p e h)
      (relVertex u (loopIndex 0 K) p e
        (ends_app_eq_tensorHom_one u h)) :=
  heq_of_eq (ofParallel_one_eq_vertex u K p e h)

/-- One step of the closed cell on a cell, in general dimension. -/
theorem heq_ofParallel_step (k : ℕ) {U X : NUpleSimplicialSpace.{w} (n + k + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    ∃ h' : HaveSameFaces k (relHom u) K
        (relVertex u (loopIndex k K) p e (h.ends_app_eq_tensorHom u))
        (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e),
      HEq (relLooping.ofParallel (k + 1) u K p e h)
        (relLooping.ofParallel k (relUnit u) K
          (relVertex u (loopIndex k K) p e (h.ends_app_eq_tensorHom u)) e h') :=
  (ofParallel_step k u K p e h).elim fun h' e₁ => ⟨h', heq_of_eq e₁⟩

variable {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X) (K : Fin n → SimplexCategory)

/-- **The closed cell of dimension two on a cell** is the closed cell of dimension one on it as an
arrow between empty legs, with the ends of the cell of the source. -/
theorem heq_ofParallel_two (p : (X.obj (op (loopIndex (1 + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (1 + 1) K))) _⦋0⦌)
    (h₂ : HaveSameFaces (1 + 1) (n := n) X K p
      ((u.app (op (loopIndex (1 + 1) K))).app (op ⦋0⦌) e))
    (h₁ : HaveSameFaces 1 (n := n + 1) X ((consFunctor n).obj (⦋1⦌, K)) p
      ((u.app (op (loopIndex (1 + 1) K))).app (op ⦋0⦌) e)) :
    ∃ (hu : HaveSameFaces 1 (n := n) (relHom u) K
        (relLooping.ofParallel 1 (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₁)
        (((relUnit u).app (op (loopIndex 1 K))).app (op ⦋0⦌) e)),
      HEq (relLooping.ofParallel (1 + 1) (n := n) u K p e h₂)
        (relVertex (relUnit u) (loopIndex 0 K)
          (relLooping.ofParallel 1 (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₁) e
          (ends_app_eq_tensorHom_one (relUnit u) hu)) := by
  have e₀ := ofParallel_one_eq_vertex (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₁
  rw [e₀]
  refine (@heq_ofParallel_step n 1 U X u K p e h₂).elim fun h' e₁ => ?_
  exact ⟨h', e₁.trans (heq_ofParallel_one (relUnit u) K _ e h')⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1 + 1)}

/-- **The long side of a cut is a closed cell.** Between empty legs, the closed cell of dimension
one on a cell with any points under its ends and constant paths is the closed cell of dimension
two on the cell. -/
theorem heq_ofCell_two (q : ((A.obj (1 : ℕ)).obj (op (loopIndex (1 + 1) K))) _⦋0⦌)
    (h₂ : closedCells.HasUnitFaces (1 + 1) (n := n) A K q)
    (h₁ : closedCells.HasUnitFaces 1 (n := n + 1) A ((consFunctor n).obj (⦋1⦌, K)) q)
    (y : (((((A.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌) ⊗
      (((A.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)).obj (op K)) _⦋0⦌)
    (hy : ((relHom (A.map (SegalGamma.unitHom (1 : ℕ)))).ends.app (op K)).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := n + 1) A ((consFunctor n).obj (⦋1⦌, K)) q h₁) =
      (((curryMap (relUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (relUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)).app (op K)).app
          (op ⦋0⦌) y) :
    HEq (closedCells.ofCell (1 + 1) (n := n) A K q h₂)
      (hoPullback.vertex
        (f := (relHom (A.map (SegalGamma.unitHom (1 : ℕ)))).ends.app (op K))
        (g := ((curryMap (relUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌) ⊗ₘ
          (curryMap (relUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)).app (op K))
        (closedCells.ofCell 1 (n := n + 1) A ((consFunctor n).obj (⦋1⦌, K)) q h₁) y hy) := by
  have e₂ := closedCells.ofCell_eq_ofParallel (1 + 1) (n := n) A K q h₂
  obtain ⟨hu, he⟩ := heq_ofParallel_two (A.map (SegalGamma.unitHom (1 : ℕ))) K q
    (closedCells.unitCell A (loopIndex (1 + 1) K) q) h₂ h₁
  refine (heq_of_eq e₂).trans (he.trans ((heq_relVertex _ _ _ _ _).trans ?_))
  have e₁ := closedCells.ofCell_eq_ofParallel 1 (n := n + 1) A
    ((consFunctor n).obj (⦋1⦌, K)) q h₁
  have hy' := (ends_app_eq_tensorHom_one (relUnit (A.map (SegalGamma.unitHom (1 : ℕ)))) hu).symm
    |>.trans ((congrArg _ e₁.symm).trans hy)
  exact heq_of_eq (hoPullback.vertex_congr _ e₁.symm (Prod.ext
    (injective_emptyLeg K (congrArg Prod.fst hy'))
    (injective_emptyLeg K (congrArg Prod.snd hy'))))

end FusionFieldTheory.Handles
