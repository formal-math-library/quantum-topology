import Canon.CobordismSingularities.Structured.Proofs.Collar.ConfigRotation
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallCollapse

/-!
# Rotations and the collapse onto walls

Rotations change no codimension, so they act on the configurations with empty links that have
only a top stratum and on those without points, and keeping the top stratum commutes with them.

## Main definitions

* `CobordismSingularities.Collar.wallModObj`, `wallEmptyModObj`: the actions.

## Main results

* `CobordismSingularities.Collar.keepTop_rotateConfig`: keeping commutes with rotating.
* `CobordismSingularities.Collar.collapseIsModHom`, `collapseLowerIsModHom`,
  `wallEmptyInclusionIsModHom`: equivariance.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
  HigherBord
open CobordismLow CobordismLow.Opens
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- Rotations keep the configurations with only a top stratum. -/
theorem mem_configWallSub_rotate (X : SingularityShape n (k + 1)) {i : Local.Index n}
    {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType (unlinkedShape X))).obj i).obj L)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (h : (configWallSub X).Mem σ) :
    (configWallSub X).Mem ((fieldPairing (rotationMap (unlinkedShape X))
      (isAdmissible_rotationMap (unlinkedShape X)) i).app L (σ, g)) :=
  ⟨mem_configSub_rotate (isRotationStable_unlinkedShape X) σ g h.1, h.2⟩

/-- Rotations keep the families without points. -/
theorem mem_configEmptySub_rotate (X : SingularityShape n (k + 1)) {i : Local.Index n}
    {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType (unlinkedShape X))).obj i).obj L)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (h : (configEmptySub X).Mem σ) :
    (configEmptySub X).Mem ((fieldPairing (rotationMap (unlinkedShape X))
      (isAdmissible_rotationMap (unlinkedShape X)) i).app L (σ, g)) :=
  h

/-- The action on the configurations with only a top stratum. -/
abbrev wallModObj (X : SingularityShape n (k + 1)) (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
      ((configWallSub X).toDiagram.obj i) :=
  subModObj (mem_configWallSub_rotate X) i

/-- The action on the families without points. -/
abbrev wallEmptyModObj (X : SingularityShape n (k + 1)) (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
      ((configEmptySub X).toDiagram.obj i) :=
  subModObj (mem_configEmptySub_rotate X) i

/-- The structure maps of the configurations with only a top stratum are equivariant. -/
theorem wallIsModHom (X : SingularityShape n (k + 1)) (i j : Local.Index n) (f : i ⟶ j) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (wallModObj X i) (wallModObj X j)
      ((configWallSub X).toDiagram.map f) :=
  subIsModHom (mem_configWallSub_rotate X) i j f

/-- The structure maps of the families without points are equivariant. -/
theorem wallEmptyIsModHom (X : SingularityShape n (k + 1)) (i j : Local.Index n) (f : i ⟶ j) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (wallEmptyModObj X i) (wallEmptyModObj X j)
      ((configEmptySub X).toDiagram.map f) :=
  subIsModHom (mem_configEmptySub_rotate X) i j f

variable {X : SingularityShape n (k + 1)}

/-- **Keeping the top stratum commutes with rotating.** -/
theorem keepTop_rotateConfig
    (γ : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    (configTopColouring X).relabel (rotateConfig γ σ)
        (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a) =
      rotateConfig γ ((configTopColouring X).relabel σ
        (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a)) :=
  Coproduct.Colouring.eq_of_mem_iff rfl (fun _ _ ↦ Iff.rfl) fun p _ _ ↦
    congrArg (fun s ↦ pointRotate (γ s) _) (by simp [IsOpenPullback.toBase])

variable (hX : IsRotationStable X)

/-- **Keeping the top stratum is equivariant.** -/
theorem collapseIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (configModObj hX i) (wallModObj X i)
      ((configCollapse X).app i) := by
  let _ := configModObj hX i
  let _ := wallModObj X i
  exact ⟨by
    ext L z
    exact Subtype.ext (keepTop_rotateConfig (stdRestrict z.1)
      (z.2.1 : StructuredFamily (fieldStructure (configType X)) _ _ _))⟩

/-- Keeping the top stratum of configurations without one is equivariant. -/
theorem collapseLowerIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (lowerModObj hX i) (wallEmptyModObj X i)
      ((configCollapseLower X).app i) := by
  let _ := lowerModObj hX i
  let _ := wallEmptyModObj X i
  exact ⟨by
    ext L z
    exact Subtype.ext (keepTop_rotateConfig (stdRestrict z.1)
      (z.2.1 : StructuredFamily (fieldStructure (configType X)) _ _ _))⟩

variable (X) in
/-- The inclusion of the families without points is equivariant. -/
theorem wallEmptyInclusionIsModHom (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (wallEmptyModObj X i) (wallModObj X i)
      ((Local.Sub.homOfLE (configEmptySub_le X)).app i) := by
  let _ := wallEmptyModObj X i
  let _ := wallModObj X i
  exact ⟨by
    ext L z
    rfl⟩

end CobordismSingularities.Collar
