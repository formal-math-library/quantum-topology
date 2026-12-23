import Canon.CobordismLurie.Equivariant.Sanity
import Canon.CobordismLurie.FixedPointsPullback
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscreteAction
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.FixedPointMapHomotopy
import Canon.Lemmas.HigherCat.UniversalSpaceFiller
import Mathlib.Algebra.Group.Action.End
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Tests for pullback to the universal space

* It is restriction along the equivariant map, composed in that order, natural in the target, and
  the identity for the identity of the universal space.
* Its underlying point is the value at the base point of the equivariant map.
* For a free contractible source it is a weak equivalence and the equivariant map does not
  matter up to homotopy; for a source that is not free it need not be one.
* Along the right translation of the universal space of a discrete group by `h`, that by `k`
  becomes that by `h * k`; for the permutations of three letters two of them give different
  pullbacks.
-/

namespace CobordismLurie.FixedPointsPullbackSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open homotopyFixedPoints (universalSpace)

universe u

variable {G P Y Y' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y] [ModObj G Y']

/-- At the vertex of an equivariant map it is restriction along that map. -/
theorem eq_precompose (v : universalSpace G ⟶ P) [IsModHom G v] :
    pullbackToUniversalSpace (CobordismLow.equivariantVertex v) Y =
      equivariantPrecompose (G := G) v Y :=
  rfl

/-- Along the identity of the universal space it is the identity of the homotopy fixed points. -/
theorem pullback_id :
    pullbackToUniversalSpace (equivariantHom.idVertex G (universalSpace G)) Y = 𝟙 _ :=
  equivariantHom.precomp_idVertex

/-- It is natural in the target. -/
theorem natural (u : (homotopyFixedPoints G P) _⦋0⦌) (f : Y ⟶ Y') [IsModHom G f] :
    equivariantPostcompose P f ≫ pullbackToUniversalSpace u Y' =
      pullbackToUniversalSpace u Y ≫ equivariantPostcompose (universalSpace G) f := by
  ext n a
  rfl

/-- Pulling back to `P'` and then to the universal space is pulling back along the composite. -/
theorem comp {P' : SSet.{u}} [ModObj G P'] (v : P' ⟶ P) [IsModHom G v]
    (u : (homotopyFixedPoints G P') _⦋0⦌) :
    equivariantPrecompose (G := G) v Y ≫ pullbackToUniversalSpace u Y =
      pullbackToUniversalSpace
        ((pullbackToUniversalSpace u P).app (op ⦋0⦌) (CobordismLow.equivariantVertex v)) Y := by
  ext n a
  rfl

/-- The underlying point of the pullback of an equivariant map is its value at the point
underlying `u`. -/
theorem forget (u : (homotopyFixedPoints G P) _⦋0⦌)
    (a : (equivariantHom G P Y).toSSet _⦋0⦌) :
    (homotopyFixedPoints.forget G Y).app (op ⦋0⦌)
        ((pullbackToUniversalSpace u Y).app (op ⦋0⦌) a) =
      a.1.app (op ⦋0⦌) (𝟙 _) ((homotopyFixedPoints.forget G P).app (op ⦋0⦌) u) :=
  homotopyFixedPoints.forget_precomp_app_zero u a

/-- For endomorphisms of the universal space the pullback has `u` first. -/
theorem order (u : (homotopyFixedPoints G (universalSpace G)) _⦋0⦌)
    (a : (equivariantHom G (universalSpace G) (universalSpace G)).toSSet _⦋0⦌) :
    ((pullbackToUniversalSpace u (universalSpace G)).app (op ⦋0⦌) a).1 = u.1.comp a.1 :=
  (congrArg Subtype.val (homotopyFixedPoints.precomp_app_zero u a)).trans
    (homotopyFixedPoints.map_app_zero_val a u)

/-- For a free source with boundary fillers it is a weak equivalence, whatever the target. -/
theorem isWeakEquivalence (hfree : IsLevelwiseFree G P)
    (hP : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ P), ∃ g : Δ[n] ⟶ P, ∂Δ[n].ι ≫ g = f)
    (u : (homotopyFixedPoints G P) _⦋0⦌) : IsWeakEquivalence (pullbackToUniversalSpace u Y) :=
  homotopyFixedPoints.isWeakEquivalence_precomp hfree hP u

/-- For a source with boundary fillers an equivariant map exists and two give homotopic
pullbacks. -/
theorem exists_and_homotopic
    (hP : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ P), ∃ g : Δ[n] ⟶ P, ∂Δ[n].ι ≫ g = f) :
    Nonempty ((homotopyFixedPoints G P) _⦋0⦌) ∧
      ∀ u u' : (homotopyFixedPoints G P) _⦋0⦌, Nonempty (SSet.Homotopy
        (pullbackToUniversalSpace u Y) (pullbackToUniversalSpace u' Y)) := by
  have hE := fun (c : SimplexCategoryᵒᵖ) (p : (universalSpace G).obj c) =>
    smulApp_universalSpace_injective G p
  refine ⟨nonempty_equivariantHom_of_free hE hP, fun u u' => ?_⟩
  obtain ⟨e⟩ := nonempty_edge_of_free hE hP u u'
  obtain ⟨H, h₀, h₁⟩ := homotopyFixedPoints.exists_homotopy_precomp (Y := Y) e
  exact ⟨{ h := H
           h₀ := h₀
           h₁ := h₁
           rel := by
             ext _ ⟨⟨_, hx⟩, _⟩
             simp at hx }⟩

/-- The universal space itself is such a source. -/
theorem universalSpace_source (G : SSet.{u}) [GrpObj G] :
    IsLevelwiseFree G (universalSpace G) ∧
      ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ universalSpace G),
        ∃ g : Δ[n] ⟶ universalSpace G, ∂Δ[n].ι ≫ g = f :=
  ⟨EquivariantSanity.universalSpace_free G, exists_universalSpace_boundary_filler G⟩

/-- From a point, which is not free for the permutations of the booleans, it need not be a weak
equivalence. -/
theorem exists_not_isWeakEquivalence :
    ∃ u : (homotopyFixedPoints (discreteSSet (Equiv.Perm Bool)) (discreteSSet PUnit.{1})) _⦋0⦌,
      ¬ IsWeakEquivalence (pullbackToUniversalSpace u
        (universalSpace (discreteSSet (Equiv.Perm Bool)))) := by
  obtain ⟨v, hv, h⟩ := EquivariantSanity.precompose_not_isWeakEquivalence
  exact ⟨CobordismLow.equivariantVertex v, h⟩

/-- The right translation of the universal space of a discrete group by `h`, an equivariant map. -/
def rightTranslation {M : Type u} [Group M] (h : M) :
    (homotopyFixedPoints (discreteSSet M) (universalSpace (discreteSSet M))) _⦋0⦌ :=
  ⟨{ app := fun c _ => ↾fun e i =>
      discreteSSet.ofPoint c (discreteSSet.toPoint (e i) * h)
     naturality := fun {c d} θ b => by
      ext e
      rfl },
    fun c b g e => funext fun i =>
      mul_assoc (discreteSSet.toPoint g) (discreteSSet.toPoint (e i)) h⟩

/-- Along the right translation by `h` the right translation by `k` becomes that by `h * k`. -/
theorem pullback_rightTranslation {M : Type u} [Group M] (h k : M) :
    (pullbackToUniversalSpace (rightTranslation h) (universalSpace (discreteSSet M))).app (op ⦋0⦌)
      (rightTranslation k) = rightTranslation (h * k) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  exact funext fun i => congrArg (discreteSSet.ofPoint c)
    (mul_assoc (discreteSSet.toPoint (e i)) h k)

/-- Two right translations of the permutations of three letters give different pullbacks. -/
theorem exists_ne :
    ∃ u u' : (homotopyFixedPoints (discreteSSet (Equiv.Perm (Fin 3)))
        (universalSpace (discreteSSet (Equiv.Perm (Fin 3))))) _⦋0⦌,
      pullbackToUniversalSpace u (universalSpace (discreteSSet (Equiv.Perm (Fin 3)))) ≠
        pullbackToUniversalSpace u' (universalSpace (discreteSSet (Equiv.Perm (Fin 3)))) := by
  refine ⟨rightTranslation (Equiv.swap 0 1), rightTranslation 1, fun h => ?_⟩
  let M := Equiv.Perm (Fin 3)
  let E := universalSpace (discreteSSet M)
  have e := congrArg (fun f : (equivariantHom (discreteSSet M) E E).toSSet ⟶
      homotopyFixedPoints (discreteSSet M) E =>
    (discreteSSet.toPoint (((f.app (op ⦋0⦌) (equivariantHom.idVertex (discreteSSet M) E)).1.app
      (op ⦋0⦌) (𝟙 _) (fun _ => discreteSSet.ofPoint _ (1 : M)) : E _⦋0⦌) 0) : M)) h
  change (1 : Equiv.Perm (Fin 3)) * Equiv.swap 0 1 = 1 * 1 at e
  exact absurd (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) e) (by decide)

end CobordismLurie.FixedPointsPullbackSanity
