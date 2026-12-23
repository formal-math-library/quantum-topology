import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.CobordismLow.Structured.Proofs.Assembly.Over
import Canon.CobordismLow.Structured.Proofs.Opens.Excision
import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.CobordismProgram.Realisation.Proofs.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# Realised bordisms with fields are special

The Segal maps of the bordisms with fields are weak equivalences, also of those with values in a
property, so the Kan replacements of their realisations are targets.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_segal_fieldBord`
* `CobordismProgram.Excision.isTarget_kanModel_realise_fieldBord`,
  `isTarget_kanModel_realisedSub_valueSub`, `isTarget_kanModel_realisedSub_valuesOver`
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat CobordismLow

namespace CobordismProgram.Excision

variable {n : ℕ}

/-- The Segal maps of isomorphic diagrams are weak equivalences together. -/
theorem isWeakEquivalence_segal_of_iso {N : ℕ} {F F' : Local.Diagram N} (e : F ≅ F') {m : ℕ}
    {k : Fin N → SimplexCategory}
    (h : HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m => F.map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k))) :
    HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m => F'.map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) := by
  have he : (Limits.Pi.lift fun β : Fin m => F'.map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) =
      e.inv.app _ ≫ (Limits.Pi.lift fun β : Fin m => F.map
        ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) ≫
        Limits.Pi.map fun _ => (e.app (Local.Index.mk 1 k)).hom :=
    Limits.Pi.hom_ext _ _ fun β => by
      simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc,
        Iso.app_hom, NatTrans.naturality, Iso.inv_hom_id_app_assoc]
  have hiso : IsIso (Limits.Pi.map fun _ : Fin m => (e.app (Local.Index.mk 1 k)).hom) :=
    inferInstance
  rw [he]
  exact (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))

/-- The Segal maps of bordisms with fields are weak equivalences. -/
theorem isWeakEquivalence_segal_fieldBord (D : FieldType n) (m : ℕ)
    (k : Fin n → SimplexCategory) :
    HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m => (Opens.fieldBord D).map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) := by
  have h := (HigherCat.Bridge.isSymmetricMonoidal_ofGammaSpace
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure D)).2 m (op k)
  have e : (fun β : Fin m => (Opens.fieldBord D).map
      ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k)) =
      fun β : Fin m => ((HigherCat.Bridge.ofGammaSpace
        (StructuredFamily.gammaSpace (fieldStructure D))).map
          (SegalGamma.segalMorphism m β)).app (op k) := funext fun β => by
    rw [Functor.uncurry_obj_map]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  rw [e]
  exact h

/-- The Kan replacement of the realisation of bordisms with fields is a target. -/
theorem isTarget_kanModel_realise_fieldBord (D : FieldType n) :
    Local.IsTarget (kanModel ((realise n).obj (Opens.fieldBord D))) :=
  isTarget_kanModel (isWeakEquivalence_segal_realise (isWeakEquivalence_segal_fieldBord D))

/-- The Kan replacement of the realisation of the bordisms all of whose values have a property
kept by linear maps is a target. -/
theorem isTarget_kanModel_realisedSub_valueSub (D : FieldType n) (P : D.Value → Prop)
    (hP : ∀ L x, P x → P (D.map L x)) :
    Local.IsTarget (kanModel (realisedSub (Opens.valueSub D P)).toDiagram) := by
  have := Opens.isIso_toValueSub D P hP
  exact isTarget_kanModel fun m k => isWeakEquivalence_segal_of_iso
    ((realise n).mapIso (asIso (Opens.toValueSub D P hP)) ≪≫
      realisedSubIso (Opens.valueSub D P))
    (isWeakEquivalence_segal_realise (isWeakEquivalence_segal_fieldBord _) m k)

/-- The Kan replacement of the realisation of the bordisms over a subset of the base is a
target. -/
theorem isTarget_kanModel_realisedSub_valuesOver {P X : Type} [TopologicalSpace P]
    [TopologicalSpace X] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] (π : C(P, X))
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) (S : Set X) :
    Local.IsTarget (kanModel (realisedSub (valuesOver π hπ S)).toDiagram) :=
  isTarget_kanModel_realisedSub_valueSub _ _ fun L v hv =>
    (classBase_map π hπ L v).symm ▸ hv

end CobordismProgram.Excision
