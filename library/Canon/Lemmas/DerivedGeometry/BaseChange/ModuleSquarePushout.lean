import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleSquare
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence
import Canon.Lemmas.InfinityCat.StrictSquareLegs

/-!
# Squares of modules over pushouts of algebras

A pushout square of semifree algebras is naturally equivalent to the strict square of two cell
extensions and their pushout.  So in a square of single modules over a pushout square, with two
parallel coCartesian sides, the side opposite to a Cartesian one is Cartesian: base change along
pushouts commutes with restriction of scalars.

## Main results

* `DerivedGeometry.exists_areNaturallyEquivalent_semifreePushoutSquare`: the normal form of
  pushout squares.
* `DerivedGeometry.isCartesianEdge_of_isPushoutSquare`,
  `DerivedGeometry.isCartesianEdge_of_isPushoutSquare'`: the fourth side, in both orientations.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k]

/-- Maps of pairs over the two edges out of the first corner of a square have one source algebra. -/
theorem alg_eq_of_square {X Y X' Y' : SemifreePair k} (g : X ⟶ Y) (f : X' ⟶ Y')
    (s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k)
    (hg : s.app _ (unitSquareEdge 0 0 1 0).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((SemifreePair.algebraFunctor k).map g)))
    (hf : s.app _ (unitSquareEdge 0 0 0 1).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((SemifreePair.algebraFunctor k).map f))) :
    X.alg = X'.alg := by
  have e : (DGAlgebra k).δ 1 (s.app _ (unitSquareEdge 0 0 1 0).edge) =
      (DGAlgebra k).δ 1 (s.app _ (unitSquareEdge 0 0 0 1).edge) :=
    ((unitSquareEdge.{u + 1} 0 0 1 0).map s).src_eq.trans
      ((unitSquareEdge.{u + 1} 0 0 0 1).map s).src_eq.symm
  rw [hg, hf] at e
  have e' := CoherentNerve.ofNerve_app_injective (semifreeAlgebras k).Obj (op ⦋0⦌)
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (1 : Fin 2) _).trans
      (e.trans (SSet.δ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
        (1 : Fin 2) _).symm))
  exact congrArg (fun F : ComposableArrows (semifreeAlgebras k).Obj 0 => F.obj 0) e'

variable [Algebra ℚ k]

/-- A pushout square of semifree algebras is naturally equivalent to the square of the pushout of
two cell extensions. -/
theorem exists_areNaturallyEquivalent_semifreePushoutSquare {B B' T : (semifreeAlgebras k).Obj}
    (φ : B.1 ⟶ B'.1) (ψ : B.1 ⟶ T.1)
    {s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hφ : s.app _ (unitSquareEdge 0 0 1 0).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap φ)))
    (hψ : s.app _ (unitSquareEdge 0 0 0 1).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap ψ)))
    (hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    ∃ E F : CellExtension B.1,
      AreNaturallyEquivalent s (strictSquare (semifreePushoutSquare E F)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨E, p, hp, -, -, hpi⟩ := CellExtension.exists_semifree_factorization (B := B) (C := B') φ
  obtain ⟨F, q, hq, -, -, hqi⟩ := CellExtension.exists_semifree_factorization (B := B) (C := T) ψ
  refine ⟨E, F, areNaturallyEquivalent_of_isPushoutSquare hs (isPushoutSquare_semifreePushout E F)
    (AreNaturallyEquivalent.symm ?_)⟩
  have hinv : ∀ {X Y : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
      (_ : InfinityCat.IsInvertibleEdge (algebraEdge f)),
      InvertsEdge (ofNerve (semifreeAlgebras k).Obj)
        (ComposableArrows.mk₁ (homOfMap (X := X) (Y := Y) f)) := fun {X Y f} hf =>
    isInvertibleEdge_of_edge_eq (f := algebraEdge f) rfl hf
  exact areNaturallyEquivalent_of_legs (semifreePushout_w E F) (hinv hpi) (hinv hqi)
    (by rw [← homOfMap_comp, hp]; exact hφ) (by rw [← homOfMap_comp, hq]; exact hψ)

/-- **The fourth side over a pushout is Cartesian.** In a square of single modules over a pushout
square of algebras with coCartesian sides `(0, 0) → (0, 1)` and `(1, 0) → (1, 1)` and Cartesian
side `(0, 0) → (1, 0)`, the side `(0, 1) → (1, 1)` is Cartesian. -/
theorem isCartesianEdge_of_isPushoutSquare' (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1})}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ moduleOneProj k))
      ((unitSquareTriangle 1 0).map (z ≫ moduleOneProj k)))
    (h₀ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 0 1).edge))
    (h₁ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 1 0 1 1).edge))
    (ht : SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 1 0).edge)) :
    SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 1 1 1).edge) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    IsCoCartesianFibration.of_isPullback (isPullback_moduleOneProj (k := k)) hM
  obtain ⟨X, Y, f, hf⟩ := SemifreePair.exists_edgeOne_eq (z.app _ (unitSquareEdge 0 0 1 0).edge)
  obtain ⟨X', T, g, hg⟩ := SemifreePair.exists_edgeOne_eq (z.app _ (unitSquareEdge 0 0 0 1).edge)
  have hφ := (congrArg ((moduleOneProj k).app _) hf).symm.trans
    (SemifreePair.moduleOneProj_edgeOne f)
  have hψ := (congrArg ((moduleOneProj k).app _) hg).symm.trans
    (SemifreePair.moduleOneProj_edgeOne g)
  have hX : X.alg = X'.alg := alg_eq_of_square f g (z ≫ moduleOneProj k) hφ hψ
  obtain ⟨R, M⟩ := X
  obtain ⟨R', M'⟩ := X'
  dsimp at hX
  subst hX
  rw [SemifreePair.algebraFunctor_map] at hψ hφ
  obtain ⟨E, F, h⟩ := exists_areNaturallyEquivalent_semifreePushoutSquare (B := R) (B' := Y.alg)
    (T := T.alg) (SemifreePair.algMap f) (SemifreePair.algMap g) hφ hψ hz
  exact hq.isCartesianEdge_of_base h
    (fun z' hz' => F.isCartesianEdge_of_cobaseSquare (B' := E.semifreeTotal) hM E.incl hz') h₀ h₁ ht

/-- The fourth side over a pushout is Cartesian, with the coordinates interchanged. -/
theorem isCartesianEdge_of_isPushoutSquare (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {z : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1})}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ moduleOneProj k))
      ((unitSquareTriangle 1 0).map (z ≫ moduleOneProj k)))
    (h₀ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (ht : SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 0 1).edge)) :
    SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 1 0 1 1).edge) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact isCartesianEdge_of_isPushoutSquare' hM (z := squareTransposition ≫ z)
    (by rw [Category.assoc]; exact isPushoutSquare_transposition _ hz) h₀ h₁ ht

end DerivedGeometry
