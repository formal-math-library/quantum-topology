/-
The head of a diagram on pairs read in a hub, compared with a head of the hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubPinnedSides

/-!
# Heads of the hub

Edges of a hub in the other direction have a head: paths joining their two sides, constant on the
degenerate ones.  A diagram on pairs read in the hub has its own head, constant on its degenerate
edges, and the paths of that head, read in the hub, are homotopic relative to their ends to those
of the head of the hub.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_hubDegenerate`: degenerate edges.
* `FusionFieldTheory.CosliceTwo.exists_hubHeadHomotopy`: **the comparison of heads.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)
  {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : C ⟶ hubPairs u)

/-- Degenerate edges in the other direction are a part of all. -/
theorem mono_hubDegenerate : Mono (hubDegenerate u) :=
  (IsSplitMono.mk' ⟨hubSide u 0, hubDegenerate_hubSide u 0⟩ :
    IsSplitMono (hubDegenerate u)).mono

/-- The degenerate edges are all edges up to homotopy, where the hub is complete Segal. -/
theorem isWeakEquivalence_hubDegenerate (h : IsCompleteNFoldSegal (relHom u)) :
    HigherCat.IsWeakEquivalence (hubDegenerate u) := by
  let Φ := freezeFunctor (0 : Fin 2) (zeroIndex 2)
  have e₀ : hubPlace.obj (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌) = Φ.obj fun _ ↦ ⦋1⦌ :=
    funext fun i ↦ by fin_cases i <;> rfl
  have e₁ : Φ.obj (zeroIndex 2) = (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have e : hubCollapse = eqToHom e₀ ≫ Φ.map (toZero _) ≫ eqToHom e₁ := funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hw : HigherCat.IsWeakEquivalence ((relHom u).map (Φ.map (toZero fun _ ↦ ⦋1⦌)).op) :=
    h.1.2 0 (zeroIndex 2) fun _ ↦ ⦋1⦌
  unfold hubDegenerate
  rw [e, op_comp, op_comp, Functor.map_comp, Functor.map_comp, eqToHom_op, eqToHom_op,
    eqToHom_map, eqToHom_map]
  have key : ∀ {A B : SSet.{0}} (p : A = B), HigherCat.IsWeakEquivalence (eqToHom p) := by
    rintro A _ rfl
    exact isWeakEquivalence_of_isIso (𝟙 A)
  exact ((key _).comp hw).comp (key _)

/-- So are those of a diagram on pairs read by equivalences in such a hub. -/
theorem isWeakEquivalence_firstLine_of_hub (h : IsCompleteNFoldSegal (relHom u))
    (hψ : ∀ q, HigherCat.IsWeakEquivalence (ψ.app q)) :
    HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) := by
  let i : hubPlace.obj (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
    fun j ↦ match j with
      | 0 => 𝟙 ⦋0⦌
      | 1 => 𝟙 ⦋0⦌
  have : IsIso (hubCellIndex ⦋0⦌) := ⟨i,
    funext fun j ↦ by fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _,
    funext fun j ↦ by fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _⟩
  have : IsIso (hubCell u ⦋0⦌) := inferInstanceAs (IsIso ((relHom u).map (hubCellIndex ⦋0⦌).op))
  have e : (firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ ψ.app _ =
      ψ.app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) ≫ hubCell u ⦋0⦌ ≫ hubDegenerate u :=
    (ψ.naturality (firstLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op).trans
      (congrArg (ψ.app _ ≫ ·) ((relHom u).map_comp _ _ |>.symm.trans (congrArg (relHom u).map
        (Quiver.Hom.unop_inj (funext fun j ↦ by
          fin_cases j <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))).symm)
  refine IsWeakEquivalence.of_comp_right (hψ (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌))) ?_
  rw [show (firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
    ψ.app (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌)) = _ from e]
  exact (hψ _).comp ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_hubDegenerate u h))

/-- The ends of a cylinder, with the interval on the other side. -/
theorem incl_braiding (S : SSet.{0}) (v : Fin 2) :
    pathSpace.incl S v ≫ (β_ (Δ[1] : SSet.{0}) S).hom =
      lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]

/-- **Heads agree in the hub.** See the module's doc. -/
theorem exists_hubHeadHomotopy (kU : ∀ K, SSet.KanComplex (U.obj K))
    (kX : ∀ K, SSet.KanComplex (X.obj K))
    (hu : HigherCat.IsWeakEquivalence (hubDegenerate u))
    (hC : HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
    {H : HigherCat.decalage (firstLine.op ⋙ C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ C} (hH : IsHead H)
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ C).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ C).map (SimplexCategory.const a.unop ⦋0⦌ 0).op) :
    ∃ (h : (Δ[1] : SSet.{0}) ⊗ (hubPairs u).obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌)) ⟶
        ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))),
      (∀ v, pathSpace.incl _ v ≫ h = hubSide u v) ∧
      (Δ[1] : SSet.{0}) ◁ hubDegenerate u ≫ h = snd _ _ ∧
      ∃ M : (Δ[1] : SSet.{0}) ⊗ C.obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌)) ⟶
          pathSpace (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))),
        pathSpace.incl _ 0 ≫ M = ψ.app _ ≫ curry h ∧
        pathSpace.incl _ 1 ≫ M = curry ((β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫
          levelReading (hubReading ψ) ⦋0⦌) ∧
        M ≫ pathEnds _ = snd _ _ ≫ ψ.app _ ≫ lift (hubSide u 0) (hubSide u 1) := by
  have : SSet.KanComplex (((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))) :=
    kanComplex_relHom_obj u kU kX _
  have := mono_hubDegenerate u
  obtain ⟨h, hh, hhs⟩ := exists_headPath (hubDegenerate u) hu (hubSide u)
    fun v ↦ hubDegenerate_hubSide u v
  refine ⟨h, hh, hhs, ?_⟩
  let sE := (firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have : Mono sE := (IsSplitMono.mk' ⟨(firstLine.op ⋙ C).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op, by
      rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]⟩ : IsSplitMono sE).mono
  let ψ₀ := ψ.app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) ≫ hubCell u ⦋0⦌
  let ψ₁ := ψ.app (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌))
  have hcell : hubCell u ⦋0⦌ ≫ hubDegenerate u =
      (hubPairs u).map (firstLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op :=
    ((relHom u).map_comp _ _).symm.trans (congrArg (relHom u).map (Quiver.Hom.unop_inj
      (funext fun i ↦ by
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))
  have hψ : sE ≫ ψ₁ = ψ₀ ≫ hubDegenerate u :=
    (ψ.naturality (firstLine.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op).trans
      ((congrArg (ψ.app _ ≫ ·) hcell.symm).trans (Category.assoc _ _ _).symm)
  let hE := (β_ (Δ[1] : SSet.{0}) _).hom ≫ H.app (op ⦋0⦌)
  have hβ : ∀ v : Fin 2,
      pathSpace.incl (C.obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌))) v ≫ hE =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ H.app (op ⦋0⦌) := fun v ↦ by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H.app (op ⦋0⦌)) ?_)
    exact incl_braiding _ v
  have hside : ∀ (v : Fin 2) (d : ⦋0⦌ ⟶ ⦋1⦌),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ v.rev = d →
      ψ₁ ≫ hubSide u v = C.map (firstLine.map d).op ≫ ψ₀ := fun v d hd ↦ by
    subst hd
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hubCell u ⦋0⦌)
      (ψ.naturality _).symm).trans (Category.assoc _ _ _))
  have hEψ : ∀ v, pathSpace.incl _ v ≫ hE ≫ ψ₀ = ψ₁ ≫ hubSide u v := fun v ↦ by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ₀) (hβ v)).trans ?_)
    fin_cases v
    · refine (congrArg (· ≫ ψ₀) (hH.start (op ⦋0⦌))).trans (hside 0 _ ?_).symm
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
        fin_cases x
        rfl))
    · refine (congrArg (· ≫ ψ₀) ((hH.finish (op ⦋0⦌)).trans ?_)).trans
        (hside 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ?_).symm
      · exact (congrArg (_ ≫ ·) ((congrArg (firstLine.op ⋙ C).map (congrArg Quiver.Hom.op
          (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)))).trans
            ((firstLine.op ⋙ C).map_id _))).trans (Category.comp_id _)
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
          fin_cases x
          rfl))
  have hEs : (Δ[1] : SSet.{0}) ◁ sE ≫ hE = snd _ _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (BraidedCategory.braiding_naturality_right _ _)).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) ((hc (op ⦋0⦌)).trans ((congrArg (fst _ _ ≫ ·)
      ((congrArg (firstLine.op ⋙ C).map (congrArg Quiver.Hom.op
        (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)))).trans
          ((firstLine.op ⋙ C).map_id _))).trans (Category.comp_id _)))).trans ?_
    exact CartesianMonoidalCategory.braiding_hom_fst _ _
  obtain ⟨M, hM₀, hM₁, hM⟩ := HigherCat.exists_headHomotopy sE (hubDegenerate u) hC hψ
    hEψ hEs hh hhs
  refine ⟨M, hM₀, hM₁.trans (congrArg (fun t ↦ MonoidalClosed.curry t) ?_), hM⟩
  exact (Category.assoc _ _ _).trans (congrArg (fun t ↦ (β_ _ _).hom ≫ H.app _ ≫ t)
    (levelReading_hubReading ψ ⦋0⦌).symm)

end FusionFieldTheory.CosliceTwo
