import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Diagonal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexExtension

/-!
# A criterion for siftedness by slices

A nonempty quasicategory is sifted as soon as, for every two objects, the simplicial set of
cocones under both of them is weakly contractible: the slices under single objects are
contractible, so that the diagonal is final over the base.  A simplicial set with an initial
vertex is weakly contractible.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Definition 5.5.8.1.

## Main results

* `SSet.isWeakEquivalence_toPt_of_isInitialVertex`: an initial vertex gives contractibility.
* `InfinityCat.isSifted_of_isWeakEquivalence_both`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {E S : SSet.{u}}

/-- Equal maps have equal values. -/
theorem app_apply_eq_of_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) (n : SimplexCategoryᵒᵖ)
    (z : A.obj n) : f.app n z = g.app n z := by rw [h]

/-- A simplicial set with an initial vertex is weakly contractible. -/
theorem isWeakEquivalence_toPt_of_isInitialVertex {x : E _⦋0⦌} (hx : IsInitialVertex_o x) :
    Canon.IsWeakEquivalence (toPt_o E) := by
  have hempty : ∀ {W : SSet.{u}} (f g : ((⊥ : E.Subcomplex) : SSet.{u}) ⟶ W), f = g := fun f g =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => z.2.elim
  obtain ⟨H, h₀, h₁, -⟩ := exists_homotopy_of_isInitialVertex hx (⊥ : E.Subcomplex)
    (fst _ _ ≫ (⊥ : E.Subcomplex).ι) (𝟙 E) (hempty _ _) (hempty _ _)
  let b : (Δ[0] : SSet.{u}) ⟶ E := const x
  refine Canon.IsWeakEquivalence.of_homotopy_inverse (toPt_o _) b
    (Homotopy.ofCylinder H (h₀.trans (comp_const _ _).symm) h₁) ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (b ≫ toPt_o _) (𝟙 _)]
  exact Homotopy.constant _

/-- The slice under a vertex is weakly contractible. -/
theorem isWeakEquivalence_toPt_coconeSpace [Quasicategory S] (a : (Δ[0] : SSet.{u}) ⟶ S) :
    Canon.IsWeakEquivalence (toPt_o (coconeSpace_o a)) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (coconeSpace_o.isWeakEquivalence_constantCocone a)).1 ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (coconeSpace_o.constantCocone a ≫ toPt_o _) (𝟙 _)]
  exact Canon.IsWeakEquivalence.of_isIso _

/-- The base change of the identity is the source of the map along which it is changed. -/
theorem baseChange.isIso_complex_id_snd {W : SSet.{u}} (ω : W ⟶ S) :
    IsIso ((baseChange.complex ω (𝟙 S)).ι ≫ snd S W) := by
  have := (baseChange.isPullback ω (𝟙 S)).isIso_fst_of_isIso
  exact this

/-- The diagonal of a quasicategory is final over it when the cocones under every two of its
vertices form a weakly contractible simplicial set. -/
theorem isDiagonalEquivalence_id [Quasicategory S]
    (h : ∀ a b : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (toPt_o (baseChange.both a b (𝟙 S) : SSet.{u}))) :
    IsDiagonalEquivalence (𝟙 S) := by
  intro a b
  have hc : ∀ c : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (toPt_o (baseChange.complex (coconeSpace_o.apex c) (𝟙 S) :
        SSet.{u})) := fun c => by
    have := baseChange.isIso_complex_id_snd (coconeSpace_o.apex c)
    rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _)
      (((baseChange.complex (coconeSpace_o.apex c) (𝟙 S)).ι ≫ snd _ _) ≫ toPt_o _)]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_toPt_coconeSpace c)
  have hpt : IsIso (fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 _) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  have hprod := ((hc a).tensorHom (hc b)).comp (Canon.IsWeakEquivalence.of_isIso (fst _ _))
  refine (Canon.IsWeakEquivalence.comp_iff_left hprod).1 ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (baseChange.diagonalMap a b (𝟙 S) ≫ _) (toPt_o _)]
  exact h a b

end SSet

namespace InfinityCat

/-- A nonempty quasicategory in which the cocones under every two objects form a weakly
contractible simplicial set is sifted. -/
theorem isSifted_of_isWeakEquivalence_both {S : SSet.{u}} [SSet.Quasicategory S]
    (hne : Nonempty (S _⦋0⦌))
    (h : ∀ a b : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (toPt_o (baseChange.both a b (𝟙 S) : SSet.{u}))) :
    IsSifted S := by
  have hid : IsRightFibration_o (𝟙 S) := fun n i _ => ⟨fun {f g} sq => ⟨⟨⟨g, by
    simpa using sq.w.symm, by simp⟩⟩⟩⟩
  have hS := (isDiagonalEquivalence_id h).isSifted_of_rightFibration hid hne
  exact ⟨hS.1, (Export.isCofinal_iff_o _).2 hS.2⟩

end InfinityCat
