import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismProgram.BaseChange.Proofs.ClassMap
import Canon.CobordismProgram.Noncompact.Proofs.Transfer

/-!
# The noncompact part with a structure, read with the last time reversed

Restricting the noncompact bordisms with a structure given by a plane bundle to topological
simplices, reflecting the last time and moving the classes along an equivariant homeomorphism of
the frames, as one which turns the orientation of the planes over, gives the bordisms with classes
meeting their upper cuts, by weak equivalences of the levels.

## Main definitions

* `CobordismProgram.Oriented.classFlip e he`: classes moved along a homeomorphism.
* `CobordismProgram.Oriented.strNcToUpper e he`: the comparison.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_strNcToUpper_app`
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon.Bordism HigherCat HigherBord CobordismLow
open CobordismGeneral.Values (revIndex revTarget timeReversal timeReversalIso reflectTimes
  reflectTimes_reflectTimes)
open CobordismLow.Opens (fieldBord fieldBordMap)
open CobordismProgram.BaseChange (classMap classMap_isAdmissible)
open CobordismProgram.Noncompact (upperSub)

noncomputable section

namespace CobordismProgram.Oriented

section Flip

variable {n : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] (e : P ≃ₜ Q)
  (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, e (g • x) = g • e x)

/-- Classes moved along a homeomorphism of the points. -/
def classFlip : fieldBord (structureClassType n P) ⟶ fieldBord (structureClassType n Q) :=
  fieldBordMap (classMap (e : C(P, Q)) he) (classMap_isAdmissible _ _)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] in
include he in
/-- The inverse homeomorphism is equivariant. -/
theorem symm_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (y : Q) :
    e.symm (g • y) = g • e.symm y :=
  e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])

/-- Moving classes there and back gives them back. -/
theorem classFlip_classFlip : classFlip e he ≫ classFlip e.symm (symm_smul e he) = 𝟙 _ := by
  ext d L σ
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  exact (Quotient.inductionOn (Opens.value (σ : StructuredFamily _ _ _ _) ⟨p, hp'⟩)
    (motive := fun q ↦ classMap (e.symm : C(Q, P)) (symm_smul e he)
      (classMap (e : C(P, Q)) he q) = q)
    fun z ↦ congrArg (Quotient.mk _) (Prod.ext (e.symm_apply_apply z.1) rfl) :)

/-- Moving classes along a homeomorphism is invertible. -/
theorem isIso_classFlip : IsIso (classFlip e he) :=
  ⟨⟨classFlip e.symm (symm_smul e he), classFlip_classFlip e he,
    classFlip_classFlip e.symm (symm_smul e he)⟩⟩

variable (P) in
/-- Reflecting classes twice gives them back. -/
theorem map_reflectTimes_structureClassType (i : Fin n) (x : (structureClassType n P).Value) :
    (structureClassType n P).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      ((structureClassType n P).map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x :=
  Quotient.inductionOn x fun z ↦ congrArg (Quotient.mk _)
    (Prod.ext rfl (funext fun j ↦ reflectTimes_reflectTimes i (z.2 j)))

end Flip

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) Q] (e : OrthonormalFrameB 2 E ≃ₜ Q)
  (he : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) x, e (g • x) = g • e x)

/-- Restriction to topological simplices, reflected, with the classes moved. -/
def strToReversed : Functor.uncurry.obj (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2) ⟶
    revIndex (1 : Fin 2) ⋙ fieldBord (structureClassType 2 Q) :=
  strToFieldBord E ≫ timeReversal 1 ≫ Functor.whiskerLeft (revIndex 1) (classFlip e he)

/-- A tuple goes to a bordism meeting its upper cuts exactly when it is noncompact. -/
theorem mem_upperSub_strToReversed_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj
      (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)).obj d).obj L) :
    (upperSub (structureClassType 2 Q)).Mem (((strToReversed e he).app d).app L p) ↔
      IsNoncompactTuple p :=
  (Noncompact.isNoncompactTuple_iff_reflectedFamily (a := L.unop) p).symm

/-- **The noncompact part with a structure, compared with the bordisms with classes meeting
their upper cuts.** -/
def strNcToUpper : Functor.uncurry.obj (PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E) ⟶
    revIndex (1 : Fin 2) ⋙ (upperSub (structureClassType 2 Q)).toDiagram where
  app d := SSet.Subcomplex.lift (B := (upperSub (structureClassType 2 Q)).set d)
    ((Functor.uncurry.map (PBordStrNcGamma.inclusion _ E) ≫ strToReversed e he).app d) (by
      rintro L _ ⟨p, rfl⟩
      exact (mem_upperSub_strToReversed_iff e he (d := d)
        (((Functor.uncurry.map (PBordStrNcGamma.inclusion _ E)).app d).app L p)).2 p.2)
  naturality d d' u := (cancel_mono ((upperSub (structureClassType 2 Q)).set d').ι).1
    ((Functor.uncurry.map (PBordStrNcGamma.inclusion _ E) ≫ strToReversed e he).naturality u)

/-- Reflected restriction is a weak equivalence at every index. -/
theorem isWeakEquivalence_strToReversed_app (d : Local.Index 2) :
    IsWeakEquivalence ((strToReversed e he).app d) := by
  have := isIso_classFlip e he
  have : IsIso (timeReversal (1 : Fin 2) (D := structureClassType 2 (OrthonormalFrameB 2 E))) :=
    (timeReversalIso 1 (map_reflectTimes_structureClassType _ 1)).isIso_hom
  exact (isWeakEquivalence_strToFieldBord d).comp (isWeakEquivalence_of_isIso
    ((timeReversal 1 ≫ Functor.whiskerLeft (revIndex 1) (classFlip e he)).app d))

/-- **The comparison is a weak equivalence at every index.** -/
theorem isWeakEquivalence_strNcToUpper_app (d : Local.Index 2) :
    IsWeakEquivalence ((strNcToUpper e he).app d) := by
  refine Noncompact.isWeakEquivalence_toUpperSub (isWeakEquivalence_strToReversed_app e he d)
    ((Functor.uncurry.map (PBordStrNcGamma.inclusion _ E)).app d) (fun L p q h ↦ Subtype.ext h)
    (fun L p ↦ ?_) rfl
  exact (mem_upperSub_strToReversed_iff e he p).trans
    ⟨fun h ↦ ⟨⟨p, h⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩

end CobordismProgram.Oriented

end
