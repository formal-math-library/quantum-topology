/-
Paths lifted through a weak equivalence with an exact projection.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFillers
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathSquare
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# Paths lifted with an exact projection

A path between images under a weak equivalence over a base comes, up to homotopy relative to its
ends, from a path with the same projection to the base, when the source lies fibred over the
base: a homotopic lift is moved along the projection of the homotopy.  So a path in the loops on
a leg between images of arrows at an object comes from a path of arrows with the same middle
edges and gives the same morphism.

## Main results

* `HigherCat.exists_path_comp_eq_of_fibration`: **the exact lift.**
* `FusionFieldTheory.pathHom_eq_of_pathArrow_eq`: homotopic paths give one morphism.
* `FusionFieldTheory.Handles.exists_exactPath`: **the exact lift of a path in the loops.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra HigherCat
open CartesianMonoidalCategory (lift fst snd lift_fst toUnit)
open HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

open FusionFieldTheory

/-- A side of a square given on the product with a point is the square on the section. -/
theorem lift_const_comp_eq_of_whiskerLeft {W : SSet.{0}} (v : Fin 2)
    {G : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ W} {P : Δ[1] ⟶ W}
    (h : Δ[1] ◁ intervalVertex v ≫ G = fst _ _ ≫ P) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ G = P := by
  have h' := congrArg (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) h
  rwa [reassoc_of% lift_fst, Category.id_comp, whiskerLeft_intervalVertex_eq,
    Category.assoc (fst _ _), reassoc_of% lift_fst, Category.id_comp] at h'

/-- **A path lifts, up to homotopy, a path joined to its projection by a square.** -/
theorem exists_path_lift_of_square {X B : SSet.{0}} [SSet.KanComplex X]
    (q : X ⟶ B) [Fibration q] {a₀ a₁ : X _⦋0⦌} (P : Δ[1] ⟶ X) (K : Δ[1] ⟶ B)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const a₀) (hP₁ : intervalVertex 1 ≫ P = SSet.const a₁)
    (F : Δ[1] ⊗ Δ[1] ⟶ B) (hF₀ : pathSpace.incl Δ[1] 0 ≫ F = SSet.const (q.app (op ⦋0⦌) a₀))
    (hF₁ : pathSpace.incl Δ[1] 1 ≫ F = SSet.const (q.app (op ⦋0⦌) a₁))
    (hFP : Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ P ≫ q)
    (hFK : Δ[1] ◁ intervalVertex 1 ≫ F = fst _ _ ≫ K) :
    ∃ π : Δ[1] ⟶ X, intervalVertex 0 ≫ π = SSet.const a₀ ∧
      intervalVertex 1 ≫ π = SSet.const a₁ ∧ π ≫ q = K ∧ pathArrow π = pathArrow P := by
  let a : Fin 2 → X _⦋0⦌ := ![a₀, a₁]
  let b := (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
  let sides : (∂Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ X :=
    boundaryOneTensorDesc (SSet.const a₀) (SSet.const a₁)
  have : Mono (intervalVertex 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨G, hG, hGP, hGs⟩ := exists_lift_tensor_of_trivialCofibration (p := q)
    (intervalVertex 0) (isWeakEquivalence_stdSimplex_one_vertex _) b F (fst _ _ ≫ P) sides
    (by
      rw [whiskerLeft_boundaryOneTensorDesc, boundary_ι_whiskerRight_comp,
        show pathSpace.incl (Δ[0] : SSet.{0}) 0 ≫ fst _ _ ≫ P = SSet.const a₀ from
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) (lift_fst _ _)).trans hP₀),
        show pathSpace.incl (Δ[0] : SSet.{0}) 1 ≫ fst _ _ ≫ P = SSet.const a₁ from
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) (lift_fst _ _)).trans hP₁),
        SSet.comp_const, SSet.comp_const])
    (by rw [hFP, Category.assoc])
    (by
      rw [boundary_ι_whiskerRight_comp, FusionFieldTheory.boundaryOneTensorDesc_comp,
        hF₀, hF₁, SSet.const_comp,
        SSet.const_comp])
  obtain ⟨hG₀, hG₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hGs
  have hGv : ∀ v, pathSpace.incl Δ[1] v ≫ G = SSet.const (a v) := by
    intro v; fin_cases v <;> assumption
  let side (v : Fin 2) : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
  have hcorner : ∀ v w, intervalVertex v ≫ side w ≫ G = SSet.const (a v) := fun v w => by
    have h := congrArg (intervalVertex w ≫ ·) (hGv v)
    simp only [SSet.comp_const] at h
    rw [← h, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    simp [side, pathSpace.incl, intervalVertex, SSet.comp_const]
  refine ⟨side 1 ≫ G, hcorner 0 1, hcorner 1 1, ?_, ?_⟩
  · rw [Category.assoc, hG, ← lift_const_comp_eq_of_whiskerLeft 1 hFK]
  · have hP' : side 0 ≫ G = P := lift_const_comp_eq_of_whiskerLeft 0 hGP
    have h := pathArrow_eq_of_constant_sides
      ((β_ (Δ[1] : SSet.{0}) Δ[1]).hom ≫ G) a fun v => by
        rw [← hGv v, ← Category.assoc]
        refine congrArg (· ≫ G) ?_
        simp [pathSpace.incl]
    have hswap : ∀ v, pathSpace.incl (Δ[1] : SSet.{0}) v ≫ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom =
        side v := fun v => by simp [side, pathSpace.incl]
    rw [reassoc_of% (hswap 0), reassoc_of% (hswap 1), hP'] at h
    exact h.symm

/-- **Paths between images over a base lift with exactly their projection.** -/
theorem exists_path_comp_eq_of_fibration {X W B : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex W] (T : X ⟶ W) (hT : IsWeakEquivalence T) (q : X ⟶ B) [Fibration q]
    (r : W ⟶ B) (hq : T ≫ r = q) {a₀ a₁ : X _⦋0⦌} (K : Δ[1] ⟶ W)
    (h₀ : intervalVertex 0 ≫ K = SSet.const (T.app (op ⦋0⦌) a₀))
    (h₁ : intervalVertex 1 ≫ K = SSet.const (T.app (op ⦋0⦌) a₁)) :
    ∃ π : Δ[1] ⟶ X, intervalVertex 0 ≫ π = SSet.const a₀ ∧
      intervalVertex 1 ≫ π = SSet.const a₁ ∧ π ≫ q = K ≫ r ∧
      pathArrow (π ≫ T) = pathArrow K := by
  obtain ⟨P, hP₀, hP₁, hP⟩ := exists_path_map_eq (φ := T) (i := 𝟙 W) hT
    (IsComponentInclusion.of_isIso _) (x := a₀) (y := a₁) K (by simpa using h₀)
    (by simpa using h₁)
  rw [Category.comp_id] at hP
  obtain ⟨F, hF₀, hF₁, hFP, hFK⟩ := exists_square_of_pathArrow_eq (P ≫ T) K
    (by rw [← Category.assoc, hP₀, SSet.const_comp])
    (by rw [← Category.assoc, hP₁, SSet.const_comp]) h₀ h₁ hP
  obtain ⟨π, hπ₀, hπ₁, hπ, hπP⟩ := exists_path_lift_of_square q P (K ≫ r) hP₀ hP₁ (F ≫ r)
    (by rw [reassoc_of% hF₀, SSet.const_comp, ← hq]; rfl)
    (by rw [reassoc_of% hF₁, SSet.const_comp, ← hq]; rfl)
    (by rw [reassoc_of% hFP, hq]) (by rw [reassoc_of% hFK])
  exact ⟨π, hπ₀, hπ₁, hπ, by rw [← pathArrow_map, hπP, pathArrow_map, hP]⟩

end HigherCat

namespace FusionFieldTheory

/-- Paths with the same ends and one arrow give one morphism. -/
theorem pathHom_eq_of_pathArrow_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    [SSet.KanComplex (X.obj (op (zeroIndex (n + 1))))] {a b : X.Obj}
    {γ γ' : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))}
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b)
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const a) (h₁' : intervalVertex 1 ≫ γ' = SSet.const b)
    (h : pathArrow γ = pathArrow γ') : pathHom γ h₀ h₁ = pathHom γ' h₀' h₁' := by
  obtain ⟨F, hF₀, hF₁, hFγ, hFγ'⟩ := exists_square_of_pathArrow_eq γ γ' h₀ h₁ h₀' h₁' h
  have hsq := pathHom_comp_pathHom_of_square F (l := SSet.const a) (r := SSet.const b) hF₀
    (lift_const_comp_eq_of_whiskerLeft 1 hFγ') (lift_const_comp_eq_of_whiskerLeft 0 hFγ) hF₁
    (SSet.comp_const _ _) (SSet.comp_const _ _) h₀' h₁'
    h₀ h₁ (SSet.comp_const _ _) (SSet.comp_const _ _)
  rwa [pathHom_const, pathHom_const, Category.comp_id, Category.id_comp] at hsq

namespace Handles

variable {m : ℕ} {X : NUpleSimplicialSpace.{0} (m + 2)}
  {F : (Fin (m + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  (hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌))

/-- The comparison with the loops keeps the edge in the middle. -/
theorem toLegsHom_id_comp_fst (K : (Fin (m + 1) → SimplexCategory)ᵒᵖ) :
    (toLegsHom (𝟙 X) hu hu).app K ≫ (hoPullbackFunctor.fst X.ends (l ⊗ₘ l)).app K =
      (hoPullbackFunctor.fst X.ends (lift (X.objPoint u) (X.objPoint u))).app K := by
  dsimp only [toLegsHom, hoPullbackFunctor.map, hoPullbackFunctor.fst]
  refine (hoPullback.map_fst (α := ((curryMap (𝟙 X)).app (op ⦋1⦌)).app K) ..).trans ?_
  rw [curryMap_id, NatTrans.id_app, NatTrans.id_app]
  exact Category.comp_id _

/-- **A path in the loops between images of arrows comes exactly**: from a path of arrows with
the same middle edges and the same morphism. -/
theorem exists_exactPath (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
    (P : Δ[1] ⟶ (legsHom l l).obj (op (zeroIndex (m + 1)))) {a₀ a₁ : (X.homSpace u u).Obj}
    (h₀ : intervalVertex 0 ≫ P = SSet.const (objMap (toLegsHom (𝟙 X) hu hu) a₀))
    (h₁ : intervalVertex 1 ≫ P = SSet.const (objMap (toLegsHom (𝟙 X) hu hu) a₁)) :
    ∃ π : Δ[1] ⟶ (X.homSpace u u).obj (op (zeroIndex (m + 1))),
      intervalVertex 0 ≫ π = SSet.const a₀ ∧ intervalVertex 1 ≫ π = SSet.const a₁ ∧
      π ≫ (hoPullbackFunctor.fst X.ends (lift (X.objPoint u) (X.objPoint u))).app _ =
        P ≫ (hoPullbackFunctor.fst X.ends (l ⊗ₘ l)).app _ ∧
      pathArrow (π ≫ (toLegsHom (𝟙 X) hu hu).app _) = pathArrow P ∧
      ∃ (q₀ : intervalVertex 0 ≫ π ≫ (toLegsHom (𝟙 X) hu hu).app (op (zeroIndex (m + 1))) =
          SSet.const (objMap (toLegsHom (𝟙 X) hu hu) a₀))
        (q₁ : intervalVertex 1 ≫ π ≫ (toLegsHom (𝟙 X) hu hu).app (op (zeroIndex (m + 1))) =
          SSet.const (objMap (toLegsHom (𝟙 X) hu hu) a₁)),
        pathHom (π ≫ (toLegsHom (𝟙 X) hu hu).app (op (zeroIndex (m + 1)))) q₀ q₁ =
          pathHom P h₀ h₁ := by
  let z := op (zeroIndex (m + 1))
  have : SSet.KanComplex ((legsHom l l).obj z) := kanComplex_legsHom_obj l l kX kF kF z
  have : SSet.KanComplex ((X.homSpace u u).obj z) := kanComplex_homSpace_obj kX _ _ z
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj z) := kX _
  have : SSet.KanComplex (((Functor.const (Fin (m + 1) → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{0})).obj z) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj z) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj z) ((X.curry _⦋0⦌).obj z)
  have : Fibration ((hoPullbackFunctor.fst X.ends (lift (X.objPoint u) (X.objPoint u))).app z) :=
    fibration_hoPullback_fst (X.ends.app z) ((lift (X.objPoint u) (X.objPoint u)).app z)
  obtain ⟨π, p₀, p₁, hfst, hπ⟩ := @exists_path_comp_eq_of_fibration _ _ _ ‹_› ‹_›
    ((toLegsHom (𝟙 X) hu hu).app z)
    (isWeakEquivalence_toLegsHom_app (𝟙 X) hu hu kX kX
      (fun M => isWeakEquivalence_of_isIso _) kF cF kF cF z)
    _ this _ (toLegsHom_id_comp_fst hu z) _ _ P h₀ h₁
  refine ⟨π, p₀, p₁, hfst, hπ, by rw [← Category.assoc, p₀, SSet.const_comp],
    by rw [← Category.assoc, p₁, SSet.const_comp], ?_⟩
  exact pathHom_eq_of_pathArrow_eq _ _ _ _ hπ

end Handles

end FusionFieldTheory

end
