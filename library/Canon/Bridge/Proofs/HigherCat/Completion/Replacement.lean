import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.Strictification

/-!
# Conditions shared by the replacements of a diagram

Two diagrams of Kan complexes receiving levelwise weak equivalences from one diagram are joined
by levelwise weak equivalences of diagrams of Kan complexes, through the functorial Kan
replacement of the three. So a condition invariant under such maps holds of one exactly when it
holds of the other; n-fold Segal spaces and symmetric monoidal functors from `Γ` are examples.

## Main results

* `HigherCat.isSymmetricMonoidal_iff_of_levelwise`
* `HigherCat.iff_of_common_source`, `HigherCat.iff_of_common_source₂`
* `HigherCat.isNFoldSegal_iff_of_common_source`
* `HigherCat.isSymmetricMonoidal_iff_of_common_source`
-/

universe u w₁ v₁ w₂ v₂

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- A weak equivalence between Kan-replaced diagrams from one between the diagrams. -/
theorem isWeakEquivalence_kanReplacement_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence (kanReplacement.map f) := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_kanReplacementUnit_app X) ?_
  rw [← kanReplacementUnit.naturality f]
  exact hf.comp (isWeakEquivalence_kanReplacementUnit_app Y)

section Source

variable {J : Type w₁} [Category.{v₁} J]

/-- A condition invariant under levelwise weak equivalences of diagrams of Kan complexes agrees
on two such diagrams that receive levelwise weak equivalences from one diagram. -/
theorem iff_of_common_source {P : (J ⥤ SSet.{u}) → Prop}
    (hP : ∀ {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y), (∀ k, SSet.KanComplex (X.obj k)) →
      (∀ k, SSet.KanComplex (Y.obj k)) → (∀ k, IsWeakEquivalence (f.app k)) → (P X ↔ P Y))
    {A X Y : J ⥤ SSet.{u}} (j : A ⟶ X) (j' : A ⟶ Y)
    (hj : ∀ k, IsWeakEquivalence (j.app k)) (hj' : ∀ k, IsWeakEquivalence (j'.app k))
    (kX : ∀ k, SSet.KanComplex (X.obj k)) (kY : ∀ k, SSet.KanComplex (Y.obj k)) : P X ↔ P Y := by
  have key : ∀ (Z : J ⥤ SSet.{u}) (i : A ⟶ Z), (∀ k, SSet.KanComplex (Z.obj k)) →
      (∀ k, IsWeakEquivalence (i.app k)) → (P Z ↔ P (A ⋙ kanReplacement)) := fun Z i kZ hi =>
    (hP (Functor.whiskerLeft Z kanReplacementUnit) kZ
        (fun _ => kanComplex_kanReplacement_obj _)
        fun _ => isWeakEquivalence_kanReplacementUnit_app _).trans
      (hP (Functor.whiskerRight i kanReplacement) (fun _ => kanComplex_kanReplacement_obj _)
        (fun _ => kanComplex_kanReplacement_obj _)
        fun k => isWeakEquivalence_kanReplacement_map (hi k)).symm
  exact (key X j kX hj).trans (key Y j' kY hj').symm

variable {K : Type w₂} [Category.{v₂} K]

/-- `iff_of_common_source` for diagrams in two variables. -/
theorem iff_of_common_source₂ {P : (K ⥤ J ⥤ SSet.{u}) → Prop}
    (hP : ∀ {X Y : K ⥤ J ⥤ SSet.{u}} (f : X ⟶ Y), (∀ m k, SSet.KanComplex ((X.obj m).obj k)) →
      (∀ m k, SSet.KanComplex ((Y.obj m).obj k)) →
        (∀ m k, IsWeakEquivalence ((f.app m).app k)) → (P X ↔ P Y))
    {A X Y : K ⥤ J ⥤ SSet.{u}} (j : A ⟶ X) (j' : A ⟶ Y)
    (hj : ∀ m k, IsWeakEquivalence ((j.app m).app k))
    (hj' : ∀ m k, IsWeakEquivalence ((j'.app m).app k))
    (kX : ∀ m k, SSet.KanComplex ((X.obj m).obj k))
    (kY : ∀ m k, SSet.KanComplex ((Y.obj m).obj k)) : P X ↔ P Y := by
  let R : (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u}) := (Functor.whiskeringRight _ _ _).obj kanReplacement
  have kR : ∀ (Z : K ⥤ J ⥤ SSet.{u}) m k, SSet.KanComplex (((Z ⋙ R).obj m).obj k) :=
    fun _ _ _ => kanComplex_kanReplacement_obj _
  have key : ∀ (Z : K ⥤ J ⥤ SSet.{u}) (i : A ⟶ Z), (∀ m k, SSet.KanComplex ((Z.obj m).obj k)) →
      (∀ m k, IsWeakEquivalence ((i.app m).app k)) → (P Z ↔ P (A ⋙ R)) := fun Z i kZ hi =>
    (hP (Functor.whiskerLeft Z ((Functor.whiskeringRight J _ _).map kanReplacementUnit)) kZ (kR Z)
        fun _ _ => isWeakEquivalence_kanReplacementUnit_app _).trans
      (hP (Functor.whiskerRight i R) (kR A) (kR Z)
        fun m k => isWeakEquivalence_kanReplacement_map (hi m k)).symm
  exact (key X j kX hj).trans (key Y j' kY hj').symm

end Source

variable {n : ℕ}

/-- n-fold Segal replacements of one diagram agree. -/
theorem isNFoldSegal_iff_of_common_source {A X Y : NUpleSimplicialSpace.{u} n} (j : A ⟶ X)
    (j' : A ⟶ Y) (hj : ∀ k, IsWeakEquivalence (j.app k)) (hj' : ∀ k, IsWeakEquivalence (j'.app k))
    (kX : ∀ k, SSet.KanComplex (X.obj k)) (kY : ∀ k, SSet.KanComplex (Y.obj k)) :
    IsNFoldSegal X ↔ IsNFoldSegal Y :=
  iff_of_common_source (P := IsNFoldSegal) isNFoldSegal_iff_of_levelwise j j' hj hj' kX kY

/-- A levelwise weak equivalence of functors from `Γ` with Kan levels preserves and reflects
symmetric monoidality. -/
theorem isSymmetricMonoidal_iff_of_levelwise {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : A ⟶ B) (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k))
    (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (hf : ∀ m k, IsWeakEquivalence ((f.app m).app k)) :
    IsSymmetricMonoidal A ↔ IsSymmetricMonoidal B := by
  refine and_congr (forall_congr' fun m =>
    isNFoldSegal_iff_of_levelwise (f.app m) (kA m) (kB m) (hf m))
    (forall_congr' fun m => forall_congr' fun k => ?_)
  have h₁ : ∀ _ : Fin m, SSet.KanComplex ((A.obj (1 : ℕ)).obj k) := fun _ => kA _ k
  have h₂ : ∀ _ : Fin m, SSet.KanComplex ((B.obj (1 : ℕ)).obj k) := fun _ => kB _ k
  have hp := isWeakEquivalence_pi_map (f := fun _ : Fin m => (f.app (1 : ℕ)).app k) fun _ => hf _ k
  have e : (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) ≫
      Limits.Pi.map (fun _ : Fin m => (f.app (1 : ℕ)).app k) =
        (f.app m).app k ≫
          Pi.lift fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app k := by
    ext β : 1
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, limit.lift_π, ← Category.assoc,
      limit.lift_π]
    exact congrArg (fun t => t.app k) (f.naturality (SegalGamma.segalMorphism m β))
  refine ⟨fun h => IsWeakEquivalence.of_comp_left (hf m k) ?_,
    fun h => IsWeakEquivalence.of_comp_right hp ?_⟩
  · rw [← e]
    exact h.comp hp
  · rw [e]
    exact (hf m k).comp h

/-- Symmetric monoidal replacements of one functor from `Γ` agree. -/
theorem isSymmetricMonoidal_iff_of_common_source
    {A X Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (j : A ⟶ X) (j' : A ⟶ Y)
    (hj : ∀ m k, IsWeakEquivalence ((j.app m).app k))
    (hj' : ∀ m k, IsWeakEquivalence ((j'.app m).app k))
    (kX : ∀ m k, SSet.KanComplex ((X.obj m).obj k))
    (kY : ∀ m k, SSet.KanComplex ((Y.obj m).obj k)) :
    IsSymmetricMonoidal X ↔ IsSymmetricMonoidal Y :=
  iff_of_common_source₂ (P := IsSymmetricMonoidal) isSymmetricMonoidal_iff_of_levelwise
    j j' hj hj' kX kY

end HigherCat
