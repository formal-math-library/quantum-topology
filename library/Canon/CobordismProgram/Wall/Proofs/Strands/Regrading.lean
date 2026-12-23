import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Restriction of local maps along a regrading of the indices

A functor `T` from the indices of diagrams in `N` directions to those of `Γ`-spaces turns
`Γ`-spaces into diagrams.  It keeps local maps as soon as the images of the labels of every
corepresentable `Γ`-space are local: then the right Kan extension of a target is a target, and
maps into it are maps out of the restrictions.

## Main results

* `CobordismProgram.Strands.isLocal_whiskerLeft_of_segal`: restriction keeps local maps.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow
open CobordismLow.Local (Diagram Index IsTarget IsLocal model corep corepMap sigmaDiagram sigmaι
  sigmaDesc segalIndex)

noncomputable section

namespace CobordismProgram.Strands

variable {N : ℕ} (T : Index N ⥤ Index 0)

/-- Right Kan extension along the regrading. -/
abbrev regradeRight : Diagram N ⥤ Diagram 0 :=
  T.ran

/-- Restriction along the regrading is left adjoint to its right Kan extension. -/
abbrev regradeAdjunction :
    (Functor.whiskeringLeft (Index N) (Index 0) SSet.{0}).obj T ⊣ regradeRight T :=
  T.ranAdjunction SSet.{0}

/-- The identification of maps into a right Kan extension is natural in the source. -/
theorem precomp_adjointIso {W W' : Diagram 0} (f : W ⟶ W') (A : Diagram N) :
    Canon.mapSpace.precomp f ((regradeRight T).obj A) ≫
        (Canon.mapSpace.adjointIso (regradeAdjunction T) W A).hom =
      (Canon.mapSpace.adjointIso (regradeAdjunction T) W' A).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft T f) A :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    (regradeAdjunction T).homEquiv_naturality_left_symm
      (Functor.whiskerRight f (MonoidalCategory.tensorRight (SSet.stdSimplex.obj l.unop))) φ

/-- The labels of the corepresentable `Γ`-space of tuples of length `r`. -/
abbrev labelsHom (r : ℕ) (k : Fin 0 → SimplexCategory) (β : Fin r) :
    T ⋙ corep (Index.mk 1 k) ⟶ T ⋙ corep (Index.mk r k) :=
  Functor.whiskerLeft T (corepMap (segalIndex r k β))

variable {T}

/-- The right Kan extension of a target, as a `Γ`-space. -/
abbrev regradeTarget (T : Index N ⥤ Index 0) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  Functor.curry.obj ((regradeRight T).obj (model C))

/-- The right Kan extension of a model is injectively fibrant. -/
theorem isInjectivelyFibrant_regradeRight {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsTarget C) : Canon.IsInjectivelyFibrant ((regradeRight T).obj (model C)) :=
  (CobordismLow.Local.isInjectivelyFibrant_model hC).of_adjunction (regradeAdjunction T)

/-- When the labels of every tuple are local after regrading, the right Kan extension of a target
is a target. -/
theorem isTarget_regradeTarget
    (hT : ∀ r k, IsLocal (sigmaDesc (labelsHom T r k)))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (hC : IsTarget C) :
    IsTarget (regradeTarget T C) where
  kan d := (isInjectivelyFibrant_regradeRight hC).kanComplex_obj d
  segal _ i := i.elim0
  special r K := by
    let G := (regradeRight T).obj (model C)
    let k := K.unop
    let W : ℕ → Diagram N := fun s ↦ T ⋙ corep (Index.mk s k)
    let M : ℕ → SSet.{0} := fun s ↦ Canon.mapSpace (W s) (model C)
    let L : ℕ → SSet.{0} := fun s ↦ ((regradeTarget T C).obj (s : SegalGamma)).obj K
    let ψ : ∀ s, M s ≅ L s := fun s ↦
      (Canon.mapSpace.adjointIso (regradeAdjunction T) (corep (Index.mk s k)) (model C)).symm ≪≫
        Canon.mapSpace.evalCorep (Index.mk s k) G
    let seg : ∀ β : Fin r, L r ⟶ L 1 := fun β ↦
      ((regradeTarget T C).map (SegalGamma.segalMorphism r β)).app K
    let P : ∀ _ : Fin r, Canon.mapSpace (sigmaDiagram fun _ : Fin r ↦ W 1) (model C) ⟶ M 1 :=
      fun β ↦ Canon.mapSpace.precomp (sigmaι (X := fun _ : Fin r ↦ W 1) β) (model C)
    let D : M r ⟶ Canon.mapSpace (sigmaDiagram fun _ : Fin r ↦ W 1) (model C) :=
      Canon.mapSpace.precomp (sigmaDesc (labelsHom T r k)) (model C)
    have hψ : ∀ β, (ψ r).hom ≫ seg β = (D ≫ P β) ≫ (ψ 1).hom := fun β ↦ by
      have h₁ : D ≫ P β = Canon.mapSpace.precomp (labelsHom T r k β) (model C) :=
        (Canon.mapSpace.precomp_comp _ _ _).symm.trans rfl
      have h₂ := precomp_adjointIso T (corepMap (segalIndex r k β)) (model C)
      rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h₂
      rw [h₁]
      change
        ((Canon.mapSpace.adjointIso (regradeAdjunction T) (corep (Index.mk r k)) (model C)).inv ≫
        (Canon.mapSpace.evalCorep (Index.mk r k) G).hom) ≫ G.map (segalIndex r k β) =
          Canon.mapSpace.precomp (labelsHom T r k β) (model C) ≫
            (Canon.mapSpace.adjointIso (regradeAdjunction T) (corep (Index.mk 1 k)) (model C)).inv ≫
            (Canon.mapSpace.evalCorep (Index.mk 1 k) G).hom
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Canon.mapSpace.precomp_corepMap (segalIndex r k β) G).symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))
    have := CobordismLow.Local.isIso_mapSpace_sigma (fun _ : Fin r ↦ W 1) (model C)
    have hD : Canon.IsWeakEquivalence D := CobordismLow.Local.isLocal_iff.1 (hT r k) C hC
    refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
    change Canon.IsWeakEquivalence (Pi.lift seg)
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (ψ r).hom)).1 ?_
    have e : (ψ r).hom ≫ Pi.lift seg = D ≫ Pi.lift P ≫ Limits.Pi.map fun _ ↦ (ψ 1).hom :=
      Pi.hom_ext _ _ fun β ↦ by
        simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
        rw [hψ, Category.assoc]
    rw [e]
    exact hD.comp ((Canon.IsWeakEquivalence.of_isIso _).comp
      (Canon.isWeakEquivalence_piMap _ fun _ ↦ Canon.IsWeakEquivalence.of_isIso _))

/-- **Restriction along the regrading keeps local maps** when the labels of every tuple are local
after it. -/
theorem isLocal_whiskerLeft_of_segal (hT : ∀ r k, IsLocal (sigmaDesc (labelsHom T r k)))
    {X Y : Diagram 0} {α : X ⟶ Y} (hα : IsLocal α) : IsLocal (Functor.whiskerLeft T α) := by
  refine CobordismLow.Local.isLocal_iff.2 fun C hC ↦ ?_
  let C' := regradeTarget T C
  have hC' := isTarget_regradeTarget hT hC
  let G := (regradeRight T).obj (model C)
  have hG := isInjectivelyFibrant_regradeRight (T := T) hC
  let u : G ⟶ model C' :=
    (Functor.currying.counitIso.app G).inv ≫ Canon.InjectiveReplacement.unit _
  have hu : Canon.IsLevelwiseWeakEquivalence u := fun d ↦ by
    have : IsIso ((Functor.currying.counitIso.app G).inv.app d) := inferInstance
    exact (Canon.IsWeakEquivalence.of_isIso _).comp
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ d)
  have hpost := fun W ↦ Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hu hG
    (CobordismLow.Local.isInjectivelyFibrant_model hC') W
  have h₁ := CobordismLow.Local.isLocal_iff.1 hα C' hC'
  have h₂ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α G) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (hpost X)).1 ?_
    rw [show Canon.mapSpace.precomp α G ≫ Canon.mapSpace.postcomp X u =
      Canon.mapSpace.postcomp Y u ≫ Canon.mapSpace.precomp α (model C') from rfl]
    exact (hpost Y).comp h₁
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
    (Canon.mapSpace.adjointIso (regradeAdjunction T) Y (model C)).hom)).1 ?_
  rw [← precomp_adjointIso T α (model C)]
  exact h₂.comp (Canon.IsWeakEquivalence.of_isIso _)

end CobordismProgram.Strands
