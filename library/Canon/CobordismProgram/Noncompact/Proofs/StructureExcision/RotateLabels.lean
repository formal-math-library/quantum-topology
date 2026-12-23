import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Labelled bordisms with rotated frames

A simplex of the orthogonal group moves the frame and the label at each point of a simplex of
labelled bordisms by its matrix at the parameter of the point.  So the simplices of the orthogonal
group act on the diagram of labelled bordisms.

## Main definitions

* `CobordismProgram.rotateField g σ`: a labelled family moved by matrices.
* `CobordismProgram.labelledModObj`: the action.

## Main results

* `CobordismProgram.labelledIsModHom`: the maps of the diagram are equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismProgram

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {L : Type} [TopologicalSpace L]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

/-- A family of labelled bordisms with the frames and labels moved by matrices depending on the
parameter. -/
def rotateField (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) :
    StructuredFamily (fieldStructure (labelType n L)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ (frameSMul (g p.1.2) (value σ p).1, g p.1.2 • (value σ p).2)
    continuous_value := by
      have hv : Continuous fun p : σ.family.total ↦ value σ p :=
        (σ.str : TangentField (labelType n L) σ.family.total).continuous_value
      have hg : Continuous fun p : σ.family.total ↦ g p.1.2 :=
        g.continuous.comp (continuous_snd.comp continuous_subtype_val)
      refine (continuous_pi fun j ↦ ?_).prodMk (hg.smul hv.snd)
      exact continuous_finsetSum _ fun i _ ↦
        (((continuous_subtype_val.comp hg).matrix_elem j i).smul ((continuous_apply i).comp hv.fst))
    isAdmissible := fun p ↦ by
      obtain ⟨hli, hmem⟩ :=
        (σ.str : TangentField (labelType n L) σ.family.total).isAdmissible p
      refine ⟨?_, fun i ↦ ?_⟩
      swap
      · show ∑ j, (g p.1.2 : Matrix (Fin n) (Fin n) ℝ) i j • (value σ p).1 j ∈ _
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j)
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul,
        ← Set.finrank]
      exact linearIndependent_iff_card_eq_finrank_span.1 hli } :
    TangentField (labelType n L) σ.family.total)⟩

/-- The constant unit matrix moves nothing. -/
theorem rotateField_one (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) :
    rotateField (ContinuousMap.const _ 1) σ = σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext (frameSMul_one _) (one_smul _ _)

/-- A product of matrices moves by one and then the other. -/
theorem rotateField_mul
    (g h : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k a) :
    rotateField (g * h) σ = rotateField g (rotateField h σ) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦
    Prod.ext (frameSMul_mul _ _ _) (mul_smul _ _ _)

/-- Moving commutes with reindexing. -/
theorem rotateField_reindex
    (g : C(Canon.TopologicalSimplex b.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (σ : StructuredFamily (fieldStructure (labelType n L)) m k b) (φ : Fin m → Option (Fin m'))
    (r : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (rotateField g σ).reindex φ r f =
      rotateField (g.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ r f) :=
  rfl

/-- The simplices of the orthogonal group act on the labelled bordisms. -/
abbrev labelledModObj (d : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((fieldBord (labelType n L)).obj d) where
  smul :=
    { app := fun c ↦ ↾fun p ↦ rotateField (a := c.unop) (stdRestrict p.1) p.2
      naturality := fun c c' f ↦ by
        ext p
        exact (congrArg (fun w ↦ rotateField (a := c'.unop) w
          (((fieldBord (labelType n L)).obj d).map f p.2 :
            StructuredFamily (fieldStructure (labelType n L)) _ _ _))
          (stdRestrict_map p.1 f.unop)).trans
            (rotateField_reindex (stdRestrict p.1) p.2 some (fun _ ↦ OrderHom.id) f.unop).symm }
  one_smul := by
    ext c p
    exact rotateField_one p.2
  mul_smul := by
    ext c p
    exact rotateField_mul (stdRestrict p.1.1) (stdRestrict p.1.2) p.2

attribute [local instance] labelledModObj

/-- The maps of the diagram commute with the action. -/
theorem labelledIsModHom (d d' : Local.Index n) (f : d ⟶ d') :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((fieldBord (labelType n L)).map f) := by
  refine (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _ _).2
    fun c g x ↦ ?_
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  exact (rotateField_reindex (a := c.unop) (stdRestrict g) x _ _ (𝟙 _)).trans
    (congrArg (fun w ↦ rotateField (a := c.unop) w _)
      (ContinuousMap.ext fun s ↦ congrArg (stdRestrict g) (by simp)))

end CobordismProgram
