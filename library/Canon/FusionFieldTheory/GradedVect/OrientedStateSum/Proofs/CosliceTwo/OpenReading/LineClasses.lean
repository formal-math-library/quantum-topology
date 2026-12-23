/-
Homotopies of lines with ends at units which follow given homotopies of lines of lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineJoins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HomotopyArrows

/-!
# Homotopies of lines along given ones

A homotopy of lines of lines between lines with strict ends at units moves, with its ends fixed,
to a homotopy of lines with ends at units.  The two paths across a square whose other sides are
constant have one arrow, so at each parameter the new homotopy has the arrow of the given one,
and so do its values at the rectangles.

## Main results

* `HigherCat.pathArrow_eq_of_constant_sides`: **squares with constant sides.**
* `FusionFieldTheory.CosliceTwo.exists_lineHomotopy_of_homotopy`: **homotopies along given ones.**
* `FusionFieldTheory.CosliceTwo.exists_lineJoin_of_homotopy`: **joins along given homotopies.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CartesianMonoidalCategory HigherCat
  HigherCat.Bridge

noncomputable section

namespace HigherCat

/-- **The two paths across a square with constant sides have one arrow.** -/
theorem pathArrow_eq_of_constant_sides {K : SSet.{0}} [SSet.KanComplex K]
    (E : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ K) (x : Fin 2 → K _⦋0⦌)
    (hE : ∀ v : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ E =
      SSet.const (x v)) :
    pathArrow (pathSpace.incl Δ[1] 0 ≫ E) = pathArrow (pathSpace.incl Δ[1] 1 ≫ E) := by
  let c := pathSpace.const K
  let Γ : (Δ[1] : SSet.{0}) ⟶ pathSpace K := MonoidalClosed.curry E
  have hP := kanComplex_pathSpace K
  have hend : ∀ v, intervalVertex v ≫ Γ = SSet.const (c.app (op ⦋0⦌) (x v)) := fun v ↦ by
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
    refine ((congrArg MonoidalClosed.curry ?_).trans (pathSpace.const_comp_const (x v)).symm).trans
      (SSet.const_comp _ _)
    rw [intervalVertex, whiskerLeft_intervalVertex, Category.assoc, hE]
  have hp : ∀ v, c.app (op ⦋0⦌) (x v) = pathEnd Γ v := fun v ↦
    ((congrArg SSet.yonedaEquiv (hend v)).trans (SSet.yonedaEquiv_const _)).symm
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_const (pathSpace K)) (pathArrow Γ)
    (p := ⟨c.app (op ⦋0⦌) (x 0)⟩) (q := ⟨c.app (op ⦋0⦌) (x 1)⟩) (hp 0).symm (hp 1).symm
  obtain ⟨a, ha⟩ := (mapSpace.bijective_mapπ₀_map (constSpaceMap c) (fun _ ↦ ‹_›)
    (fun _ ↦ hP) (fun _ ↦ isWeakEquivalence_pathSpace_const K) (x 0) (x 1)).2 w
  let A : HoArrow (constSimplicialSpace K) := ⟨x 0, x 1, a⟩
  have hΓ : pathArrow Γ = A.map (constSpaceMap c) := hw.symm.trans
    (congrArg (fun t ↦ (⟨c.app (op ⦋0⦌) (x 0), c.app (op ⦋0⦌) (x 1), t⟩ :
      HoArrow (constSimplicialSpace (pathSpace K)))) ha.symm)
  have key : ∀ i, pathArrow (pathSpace.incl Δ[1] i ≫ E) = A.map (constSpaceMap (𝟙 K)) := fun i ↦ by
    rw [show pathSpace.incl Δ[1] i ≫ E = Γ ≫ pathSpace.ev K i by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry], ← pathArrow_map, hΓ,
      HoArrow.map_map, ← Functor.map_comp, pathSpace.const_ev]
  rw [key, key]

end HigherCat

namespace FusionFieldTheory.CosliceTwo

open HigherCat.NUpleSimplicialSpace
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {W : SSet.{0}}
  {x x' : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
  {a a' : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
    (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
  (ha : x ≫ lineEnds (familyObjUnit T) =
    a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
  (ha' : x' ≫ lineEnds (familyObjUnit T) =
    a' ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
  (H : (Δ[1] : SSet.{0}) ⊗ W ⟶ relTwo (familyObjUnit T))
  (hH₀ : pathSpace.incl W 0 ≫ H = hoPullback.lift ha)
  (hH₁ : pathSpace.incl W 1 ≫ H = hoPullback.lift ha')

include hH₀ hH₁

/-- **Homotopies with ends at units along given ones**: a homotopy of lines of lines between lines
with strict ends at units gives a homotopy of lines with strict ends at units which has, at each
parameter, the arrow of the lines of the given one. -/
theorem exists_lineHomotopy_of_homotopy (hT : ∀ n, IsTarget (T.obj n)) :
    ∃ G : (Δ[1] : SSet.{0}) ⊗ W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)),
      pathSpace.incl W 0 ≫ G = x ∧ pathSpace.incl W 1 ≫ G = x' ∧
      G ≫ lineEnds (familyObjUnit T) = (H ≫ hoPullback.snd _ _) ≫
        ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) ∧
      ∀ c : W _⦋0⦌, pathArrow (lift (𝟙 _) (SSet.const c) ≫ G) =
        pathArrow (lift (𝟙 _) (SSet.const c) ≫ H ≫ hoPullback.fst _ _) := by
  have := kanComplex_lines hT ⦋1⦌
  have := kanComplex_lines hT ⦋0⦌
  have := kanComplex_unitPairs (T := T) hT
  have := fibration_lineEnds hT
  obtain ⟨G, M, hG₀, hG₁, hG, hM₀, hM₁, hM⟩ := exists_strict_homotopy_along ha ha' H hH₀ hH₁
  refine ⟨G, hG₀, hG₁, hG, fun c ↦ ?_⟩
  let s : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ W := lift (𝟙 _) (SSet.const c)
  let E : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)) :=
    lift (snd _ _ ≫ s) (fst _ _) ≫ M
  have h₀ : pathSpace.incl Δ[1] 0 ≫ E = s ≫ H ≫ hoPullback.fst _ _ := by
    rw [← hM₀, ← Category.assoc, ← Category.assoc s]
    congr 1
  have h₁ : pathSpace.incl Δ[1] 1 ≫ E = s ≫ G := by
    rw [← hM₁, ← Category.assoc, ← Category.assoc s]
    congr 1
  have hside : ∀ v : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ E =
      SSet.const ((pathSpace.incl W v ≫ H ≫ hoPullback.fst _ _).app (op ⦋0⦌) c) := fun v ↦ by
    rw [← SSet.const_comp c (pathSpace.incl W v ≫ H ≫ hoPullback.fst _ _)]
    have e : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫
        lift (snd _ _ ≫ s) (fst (Δ[1] : SSet.{0}) Δ[1]) =
          lift (SSet.const c) (𝟙 _) ≫ pathSpace.incl W v ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
          simp [s, pathSpace.incl, SSet.comp_const]
    rw [← Category.assoc, e, Category.assoc, hM]
    exact lift_fst_assoc _ _ _
  refine Eq.trans (congrArg pathArrow h₁.symm) (Eq.trans ?_ (congrArg pathArrow h₀))
  exact (pathArrow_eq_of_constant_sides E _ hside).symm

/-- **The join along a given homotopy**: values at the rectangles over the cylinder, those of
lines which have at each parameter the arrow of the lines of the given homotopy. -/
theorem exists_lineJoin_of_homotopy (hT : ∀ n, IsTarget (T.obj n)) :
    ∃ G : (Δ[1] : SSet.{0}) ⊗ W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)),
      (∀ c : W _⦋0⦌, pathArrow (lift (𝟙 _) (SSet.const c) ≫ G) =
        pathArrow (lift (𝟙 _) (SSet.const c) ≫ H ≫ hoPullback.fst _ _)) ∧
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 0 ≫ (lineMaps G).map f g hb = (lineMaps x).map f g hb) ∧
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 1 ≫ (lineMaps G).map f g hb = (lineMaps x').map f g hb) ∧
      ∀ v, ∃ l, (lineMaps G).map v v (isBelow_self v) =
        l ≫ (familyUnit (modelFamily T)).app _ := by
  obtain ⟨G, h₀, h₁, hG, hc⟩ := exists_lineHomotopy_of_homotopy ha ha' H hH₀ hH₁ hT
  exact ⟨G, hc, fun f g hb ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₀),
    fun f g hb ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁),
    exists_lineMaps_unit hG⟩

end FusionFieldTheory.CosliceTwo
