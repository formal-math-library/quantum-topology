/-
The orthogonal group rotating the continuous framed bordisms.
-/
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.CobordismLow.Structured.Proofs.Frames.Rotate
import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits
import Canon.Lemmas.FusionFieldTheory.Rotation.Precomposition

/-!
# Rotations of the continuous framed bordisms

The simplices of the orthogonal group change the framings of the continuous families parameter
by parameter, and restriction of smooth families to topological simplices commutes with this.
So the coherent transformations out of the continuous model carry an action of the orthogonal
group, and they map equivariantly to those out of the smooth one.

## Main definitions

* `FusionFieldTheory.Rotation.rotateFamily g σ`: a family with its framing rotated.
* `FusionFieldTheory.Rotation.continuousModObj d`: the action on the continuous model.

## Main results

* `FusionFieldTheory.Rotation.isModHom_toContinuousBord_app`: restriction is equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (continuousBord toContinuousBord stdRestrict)

noncomputable section

namespace FusionFieldTheory.Rotation

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A family with its framing changed by a family of orthogonal matrices. -/
def rotateFamily (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (framingStructure n) m k a) :
    StructuredFamily (framingStructure n) m k a :=
  ⟨σ.family, (σ.str : Framing _).changeBy g⟩

/-- Rotations commute with reindexing. -/
theorem rotateFamily_reindex
    (g : C(Canon.TopologicalSimplex b.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (framingStructure n) m k b) (φ : Fin m → Option (Fin m'))
    (h : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (rotateFamily g σ).reindex φ h f =
      rotateFamily (g.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ h f) :=
  rfl

/-- Rotating by the unit changes nothing. -/
theorem rotateFamily_one (σ : StructuredFamily (framingStructure n) m k a) :
    rotateFamily (ContinuousMap.const _ 1) σ = σ :=
  congrArg (Sigma.mk σ.family) (Framing.ext (funext fun _ ↦ Canon.frameSMul_one _))

/-- Rotations in succession multiply. -/
theorem rotateFamily_mul
    (g h : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (framingStructure n) m k a) :
    rotateFamily ⟨fun s ↦ g s * h s, g.continuous.mul h.continuous⟩ σ =
      rotateFamily g (rotateFamily h σ) :=
  congrArg (Sigma.mk σ.family) (Framing.ext (funext fun _ ↦ Canon.frameSMul_mul _ _ _))

/-- The rotations of the values of the continuous model, as an action. -/
abbrev continuousModObj (d : CobordismLow.Local.Index n) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Functor.uncurry.obj (continuousBord n)).obj d) where
  smul :=
    { app := fun L ↦ ↾fun p ↦
        rotateFamily (a := L.unop) (stdRestrict p.1)
          (p.2 : StructuredFamily (framingStructure n) _ _ L.unop)
      naturality := fun L L' θ ↦ by
        ext p
        exact congrArg (fun w ↦ rotateFamily (a := L'.unop) w
          (((Functor.uncurry.obj (continuousBord n)).obj d).map θ p.2 :
            StructuredFamily (framingStructure n) _ _ _))
          (CobordismLow.stdRestrict_map p.1 θ.unop) }
  one_smul := by
    ext L p
    exact rotateFamily_one (a := L.unop)
      (p.2 : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop)
  mul_smul := by
    ext L p
    exact rotateFamily_mul (a := L.unop) (stdRestrict p.1.1) (stdRestrict p.1.2)
      (p.2 : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop)

attribute [local instance] continuousModObj

/-- The maps of the continuous model are equivariant. -/
theorem isModHom_continuousBord_map (d d' : CobordismLow.Local.Index n) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((Functor.uncurry.obj (continuousBord n)).map f) := by
  refine (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    _ _ _).2 fun L g σ ↦ ?_
  refine (CobordismLow.Opens.gammaSpace_map_apply f _).trans (Eq.trans ?_ (congrArg
    (fun τ ↦ rotateFamily (a := L.unop) (stdRestrict g) τ)
    (CobordismLow.Opens.gammaSpace_map_apply f σ)).symm)
  refine (rotateFamily_reindex (stdRestrict g)
    (σ : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop) _ _
    (𝟙 L.unop)).trans (congrArg (fun w ↦ rotateFamily w _) (ContinuousMap.ext fun s ↦ ?_))
  exact congrArg (stdRestrict g) (DFunLike.congr_fun (Canon.TopologicalSimplex.map_id L.unop) s)

attribute [local instance] isModHom_continuousBord_map CobordismLow.framedBordModObj
  CobordismLow.framedBordIsModHom

/-- **Restriction of smooth families to topological simplices is equivariant.** -/
theorem isModHom_toContinuousBord_app (d : CobordismLow.Local.Index n) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      ((toContinuousBord n).app d) :=
  (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    _ _ _).2 fun L g p ↦ CobordismLow.toOfDim_rotate (a := L.unop) g p

end FusionFieldTheory.Rotation
