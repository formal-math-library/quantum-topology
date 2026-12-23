/-
Homotopy classes of maps into injectively fibrant diagrams.
-/
import Canon.HigherCat.PathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Homotopy

/-!
# Homotopy classes of maps into fibrant diagrams

Maps of diagrams into an injectively fibrant one are compared in the components of the mapping
space. There a levelwise weak equivalence cancels on the left, the two ends of a family of paths
agree, and a map with the restriction of a monomorphism in the class of a given map can be moved
within its class so that the restriction is that map.

## Main results

* `FusionFieldTheory.sameClass_of_precomp`, `FusionFieldTheory.sameClass_of_paths`.
* `FusionFieldTheory.exists_sameClass_restrict_eq`: **moving a map to a given restriction.**
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {A B Y Y' : J ⥤ SSet.{u}}

/-- Two maps lie in one component of the mapping space. -/
abbrev SameClass (f g : B ⟶ Y) : Prop :=
  SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom g)

/-- A levelwise weak equivalence cancels on the left. -/
theorem sameClass_of_precomp (hY : Canon.IsInjectivelyFibrant Y) {i : A ⟶ B}
    (hi : Canon.IsLevelwiseWeakEquivalence i) {f g : B ⟶ Y}
    (h : SameClass (i ≫ f) (i ≫ g)) : SameClass f g := by
  have hw := Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hi hY
  refine hw.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
  exact h

/-- The constant paths in the values of a diagram. -/
def constPaths (Y : J ⥤ SSet.{u}) : Y ⟶ Canon.pathDiagram Y where
  app j := HigherCat.pathSpace.const (Y.obj j)
  naturality _ _ _ :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans ((congrArg MonoidalClosed.curry
      (CartesianMonoidalCategory.whiskerLeft_snd _ _)).trans
      (MonoidalClosed.curry_natural_right _ _))

/-- The ends of constant paths. -/
theorem constPaths_eval (Y : J ⥤ SSet.{u}) (e : Fin 2) :
    constPaths Y ≫ Canon.pathDiagram.eval Y e = 𝟙 Y :=
  NatTrans.ext (funext fun j ↦ HigherCat.pathSpace.const_ev (Y.obj j) e)

/-- The two ends of a family of paths lie in one component. -/
theorem sameClass_of_paths (hY : Canon.IsInjectivelyFibrant Y) (H : B ⟶ Canon.pathDiagram Y) :
    SameClass (H ≫ Canon.pathDiagram.eval Y 0) (H ≫ Canon.pathDiagram.eval Y 1) := by
  have hc := constPaths_eval Y
  have hK := fun j ↦ hY.kanComplex_obj j
  have hw : Canon.IsLevelwiseWeakEquivalence (constPaths Y) := fun j ↦
    (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hK 0 j)).1
      ((congrArg Canon.IsWeakEquivalence (NatTrans.congr_app (hc 0) j)).mpr
        (Canon.IsWeakEquivalence.id _))
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left H
    (sameClass_of_precomp hY hw (by rw [hc, hc]))

/-- **Moving a map to a given restriction.** A map whose restriction along a monomorphism lies in
the component of another map lies in the component of one with exactly that restriction. -/
theorem exists_sameClass_restrict_eq (hY : Canon.IsInjectivelyFibrant Y) (j : A ⟶ B) [Mono j]
    (Φ : B ⟶ Y) {φ : A ⟶ Y} (h : SameClass (j ≫ Φ) φ) :
    ∃ Φ' : B ⟶ Y, j ≫ Φ' = φ ∧ SameClass Φ Φ' := by
  have := Canon.mapSpace.kanComplex (X := A) hY
  have := Canon.mapSpace.fibration_precomp j hY
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  obtain ⟨y, hy, hy'⟩ := Canon.exists_lift_edge (Canon.mapSpace.precomp j Y)
    (Canon.mapSpace.ofHom Φ) 1 e.edge (e.src_eq.trans (Canon.mapSpace.precomp_ofHom j Φ).symm)
  obtain ⟨Φ', hΦ⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace B Y).δ 0 y)
  refine ⟨Φ', Canon.mapSpace.ofHom_injective ?_, ?_⟩
  · rw [← Canon.mapSpace.precomp_ofHom, hΦ, ← e.tgt_eq, ← hy']
    exact ConcreteCategory.congr_hom
      ((Canon.mapSpace.precomp j Y).naturality (SimplexCategory.δ (0 : Fin 2)).op) y
  · rw [SameClass, hΦ, ← hy]
    exact SSet.π₀.sound (SSet.Edge.mk' y)

end FusionFieldTheory
