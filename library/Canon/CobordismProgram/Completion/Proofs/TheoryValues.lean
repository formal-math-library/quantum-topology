import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismProgram.Completion.Proofs.Invertible
import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Groupoid

/-!
# Values of theories in Γ-spaces

A theory of framed bordisms in a special `Γ`-space, grouplike or not, takes its values at objects
among the invertible ones, as they have duals. The same holds for every diagram to which the
orbits of framed points map by a local map reaching all classes of objects.

## Main results

* `CobordismProgram.isInvertibleObj_evalAt_framed`
* `CobordismProgram.isInvertibleObj_evalAt_of_isLocal`: descent from framed points.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord CobordismLow
open CobordismLow.DimensionTwo.DualPart (isIso_postcomp)

noncomputable section

namespace CobordismProgram

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ} {D : SegalGamma ⥤ SSet.{0}}

/-- Invertibility in a special `Γ`-space does not depend on the dimension. -/
theorem isInvertibleObj_constantTarget (hD : IsSegalSpecial D) (N : ℕ) {x : (D.obj (1 : ℕ)) _⦋0⦌}
    (h : IsInvertibleObj (constantTarget 0 D) x) : IsInvertibleObj (constantTarget N D) x := by
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := h
  have key : ∀ {a b : (D.obj (1 : ℕ)) _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      IsEquivalentObj ((constantTarget N D).obj (1 : ℕ)) a b := fun h =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      ((isSymmetricMonoidalComplete_constantTarget hD N).2 _) _ _).2 h
  exact ⟨y, p, e, key h₀, key h₁, key h₂⟩

/-- A theory of framed bordisms in a special `Γ`-space sends every object to an invertible
one. -/
theorem isInvertibleObj_evalAt_framed (hD : IsSegalSpecial D)
    (Z : (coherentNat (Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)))
      (Functor.uncurry.obj (constantTarget (n + 1) D))) _⦋0⦌)
    (p : ((Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1))).obj
      (objectIndex (n + 1))) _⦋0⦌) :
    IsInvertibleObj (constantTarget (n + 1) D)
      ((coherentNat.evalAt (objectIndex (n + 1)) p).app (op ⦋0⦌) Z) := by
  obtain ⟨T, ι, -, -, hT, hland⟩ := CobordismGeneral.DualPart.exists_framedPart
    (constantTarget (n + 1) D) (isSymmetricMonoidalComplete_constantTarget hD _)
  obtain ⟨t, ht⟩ := hland ((coherentNat.precomp (fst _ _) _).app (op ⦋0⦌) Z) (1 : ℕ)
    (op (zeroIndex (n + 1))) p
  have h := isInvertibleObj_constantTarget hD (n + 1) (isInvertibleObj_app_of_hasDuals ι hT t)
  refine (congrArg (IsInvertibleObj _) (ht.trans ?_)).mp h
  exact congrArg (fun f => f.app (op ⦋0⦌) Z)
    (coherentNat.precomp_evalAt (fst (Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)))
      (cellDiagram (op (zeroIndex (n + 1))))) (objectIndex (n + 1))
      (p, ULift.up (Quot.mk _ (toZero (zeroIndex (n + 1))))))

section Descent

variable {O F : Local.Diagram (n + 1)}

/-- A theory on a diagram whose objects all come from framed points takes its values among the
invertible ones. -/
theorem isIso_postcomp_inclusion_of_framedPoints (hD : IsSegalSpecial D)
    (hpt : ∀ y : (O.obj (objectIndex (n + 1))) _⦋0⦌,
      ∃ (τ : Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)) ⟶ O)
        (σ : ((Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1))).obj
          (objectIndex (n + 1))) _⦋0⦌),
        (τ.app (objectIndex (n + 1))).app (op ⦋0⦌) σ = y) :
    IsIso (coherentNat.postcomp O
      (Functor.uncurry.map (picardSubgroupoid.inclusion (constantTarget (n + 1) D)))) := by
  have hC := isSymmetricMonoidalComplete_constantTarget hD (n + 1)
  refine isIso_postcomp (fun d => isComponentInclusion_picard hC d.1 d.2) fun Z d x => ?_
  refine (mem_range_inclusion_iff_part d.1 d.2 _).2 fun φ => ⟨fun g => ?_, fun j _ _ g => ?_⟩
  · let f : d ⟶ objectIndex (n + 1) := (φ, g.op)
    refine (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _)
      (coherentNat.π₀_mk_evalAt_map Z f x)).1 ?_
    obtain ⟨τ, σ, hσ⟩ := hpt ((O.map f).app (op ⦋0⦌) x)
    rw [← hσ, ← coherentNat.precomp_evalAt τ _ σ]
    exact isInvertibleObj_evalAt_framed hD ((coherentNat.precomp τ _).app (op ⦋0⦌) Z) σ
  · exact isInvertible_degenerate
      ((NUpleSimplicialSpace.const (n + 1) (D.obj (1 : ℕ))).cellLine j) _

/-- **Descent.** If all objects of `O` come from framed points and `j : O ⟶ F` is local, every
theory on `F` in a special `Γ`-space sends every object to an invertible one. -/
theorem isInvertibleObj_evalAt_of_isLocal (hD : IsSegalSpecial D) (j : O ⟶ F)
    (hj : Local.IsLocal j)
    (hpt : ∀ y : (O.obj (objectIndex (n + 1))) _⦋0⦌,
      ∃ (τ : Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1)) ⟶ O)
        (σ : ((Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1))).obj
          (objectIndex (n + 1))) _⦋0⦌),
        (τ.app (objectIndex (n + 1))).app (op ⦋0⦌) σ = y)
    (Z : (coherentNat F (Functor.uncurry.obj (constantTarget (n + 1) D))) _⦋0⦌)
    (p : (F.obj (objectIndex (n + 1))) _⦋0⦌) :
    IsInvertibleObj (constantTarget (n + 1) D)
      ((coherentNat.evalAt (objectIndex (n + 1)) p).app (op ⦋0⦌) Z) := by
  have hC := isSymmetricMonoidalComplete_constantTarget hD (n + 1)
  have hP := isSymmetricMonoidalComplete_picardSubgroupoid hC
  let ι := picardSubgroupoid.inclusion (constantTarget (n + 1) D)
  have := isIso_postcomp_inclusion_of_framedPoints hD hpt
  let post := coherentNat.postcomp O (Functor.uncurry.map ι)
  obtain ⟨c, hc⟩ := (hj _ (Local.isTarget_of_isSymmetricMonoidalComplete hP)).bijective_mapπ₀.2
    (.mk ((inv post).app (op ⦋0⦌) ((coherentNat.precomp j _).app (op ⦋0⦌) Z)))
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  have hW : SSet.π₀.mk ((coherentNat.postcomp _ (Functor.uncurry.map ι)).app (op ⦋0⦌) W) =
      SSet.π₀.mk Z := by
    refine (hj _ (Local.isTarget_of_isSymmetricMonoidalComplete hC)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    have h := congrArg (SSet.mapπ₀ post) ((SSet.mapπ₀_mk _ W).symm.trans hc)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply (inv post) post,
      IsIso.inv_hom_id] at h
    exact (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) W)
      (coherentNat.precomp_postcomp j (Functor.uncurry.map ι)))).symm.trans h
  refine (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _) ?_).1
    (Picard.isInvertibleObj_objMap_inclusion _
      ((coherentNat.evalAt (objectIndex (n + 1)) p).app (op ⦋0⦌) W))
  have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt
    (G := Functor.uncurry.obj (constantTarget (n + 1) D)) (objectIndex (n + 1)) p)) hW
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    coherentNat.postcomp_evalAt] at h
  exact h

end Descent

/-- Every vertex of the orbits comes from a framed point. -/
theorem exists_orbitAtPoint_eq {P : Type} [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) P]
    (y : ((pointOrbits (n := n + 1) P).obj (objectIndex (n + 1))) _⦋0⦌) :
    ∃ (p₀ : P) (σ : ((Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1))).obj
        (objectIndex (n + 1))) _⦋0⦌),
      ((orbitAtPoint p₀).app (objectIndex (n + 1))).app (op ⦋0⦌) σ = y := by
  obtain ⟨⟨σ, u⟩, rfl⟩ := Quot.exists_rep y
  let u' : C(ExtSimplex 0, P) := u
  refine ⟨u' ⟨fun _ => 1, Fin.sum_univ_one _⟩, σ, congrArg (fun w => Quot.mk _ (σ, w)) ?_⟩
  exact ContinuousMap.ext fun (s : ExtSimplex 0) => congrArg u' (Subsingleton.elim _ s)

end CobordismProgram
