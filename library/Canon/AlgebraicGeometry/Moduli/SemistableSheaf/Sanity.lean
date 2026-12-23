import Canon.AlgebraicGeometry.Moduli.SemistableSheaf
import Canon.Lemmas.ComplementaryLemmas.FinitePolarisation.ComplexPoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
Tests for the moduli of semistable sheaves. Families are tested on their geometric fibres: on the
spectrum of the complex numbers, over that of the real numbers, the structure sheaf is a semistable
family; it is stable over the real point, and no stable family. The open sets of the GIT
construction are determined by geometric points.
-/

namespace AlgebraicGeometry.Scheme

open CategoryTheory Limits Polynomial ComplementaryLemmas.FinitePolarisation

namespace RelativePolarisation

/-- The structure sheaf of `Spec ℂ`, as a sheaf on the fibre of `Spec ℂ ⟶ Spec ℝ`. -/
noncomputable abbrev complexSheaf : (pullback complexToReal (𝟙 (Spec (.of ℝ)))).Modules :=
  SheafOfModules.unit _

/-- Over the real numbers, the structure sheaf of `Spec ℂ` is a semistable family with Hilbert
polynomial `2`. -/
theorem isRelativelySemistable_complexSheaf : (polarisation complexToReal).IsRelativelySemistable
    (fun H => H.IsSlopeSemistable) (𝟙 _) (C 2) complexSheaf :=
  isRelativelySemistable (Iso.refl _)

/-- Why the fibres are geometric: the structure sheaf of `Spec ℂ` is stable over the real point, but
it is no stable family, since it is not stable over a complex point, where the scheme has two
points. -/
theorem not_isRelativelyStable_complexSheaf :
    ((polarisation complexToReal).fibre ℝ (𝟙 _ ≫ 𝟙 _)).IsSlopeStable
        ((Modules.pullback (baseChangeMap complexToReal (𝟙 _) rfl)).obj complexSheaf) ∧
      ∀ P, ¬ (polarisation complexToReal).IsRelativelySemistable (fun H => H.IsSlopeStable) (𝟙 _) P
        complexSheaf :=
  ⟨isSlopeStable_real (Iso.refl _), not_isRelativelySemistable (Iso.refl _)⟩

end RelativePolarisation

namespace GITConstruction

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {Pol : RelativePolarisation f} {P : ℚ[X]} {m : ℕ}

/-- Every point of a scheme is the image of a geometric point. -/
theorem exists_geometricPoint {Y : Scheme.{u}} (x : Y) : ∃ (K : Type u) (_ : Field K)
    (_ : IsAlgClosed K) (t : Spec (.of K) ⟶ Y), ∀ p, t p = x :=
  ⟨AlgebraicClosure (Y.residueField x), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField x) _)) ≫ Y.fromSpecResidueField x,
    fun _ => Y.fromSpecResidueField_apply x _⟩

/-- `Q₃ ⊆ Q₂ ⊆ Q₁`. -/
theorem Q₃_le_Q₂_le_Q₁ (G : GITConstruction Pol P m) : G.Q₃ ≤ G.Q₂ ∧ G.Q₂ ≤ G.Q₁ := by
  refine ⟨fun x hx => ?_, fun x hx => ((G.mem_Q₂ x).1 hx).1⟩
  obtain ⟨K, _, _, t, ht⟩ := exists_geometricPoint x
  have p : (Spec (.of K) : Scheme.{u}) := default
  exact ht p ▸ ((G.mem_Q₃ K t p).1 (ht p ▸ hx)).1

end GITConstruction

end AlgebraicGeometry.Scheme
