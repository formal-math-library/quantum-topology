import Canon.HigherCat.Gamma
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Stable
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Tuples
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal

/-!
# The symmetric monoidal n-fold Segal space of bordisms

The tuples of disjoint bordisms form a functor from Segal's category `Γ`. The Segal maps list the
bordisms of a tuple, and they are weak homotopy equivalences at every level. So every levelwise Kan
replacement of this functor is a symmetric monoidal `d`-fold Segal space, for every number `d` of
directions.

## Main results

* `AdditionalLemmas.PBordSegal.isSymmetricMonoidal_of_isWeakEquivalence`: the Kan replacements.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Limits

namespace AdditionalLemmas.PBordSegal

variable {n d : ℕ}

/-- The Segal maps of the tuples of disjoint bordisms are weak homotopy equivalences. -/
theorem isWeakEquivalence_pi_lift_segalMorphism (n m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((PBordGamma n d).map (SegalGamma.segalMorphism m β)).app K) := by
  have : IsIso (PBordGamma.single (n := n) K) :=
    ⟨PBordGamma.entry 0 _, PBordGamma.single_entry _, PBordGamma.entry_single _⟩
  have e : (Pi.lift fun β : Fin m =>
      ((PBordGamma n d).map (SegalGamma.segalMorphism m β)).app K) =
      (Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β K) ≫
        Limits.Pi.map fun _ : Fin m => PBordGamma.single (n := n) K :=
    Limits.Pi.hom_ext _ _ fun β => by simp [PBordGamma.map_segalMorphism_app]
  rw [e]
  exact (isWeakEquivalence_pi_lift_entry n m K).comp (isWeakEquivalence_of_isIso _)

/-- **The symmetric monoidal `d`-fold Segal space of bordisms.** Every levelwise Kan replacement of
the tuples of disjoint bordisms is a symmetric monoidal `d`-fold Segal space. -/
theorem isSymmetricMonoidal_of_isWeakEquivalence {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    {i : PBordGamma n d ⟶ B} (hi : ∀ m K, IsWeakEquivalence ((i.app m).app K))
    (hB : ∀ m K, SSet.KanComplex ((B.obj m).obj K)) : IsSymmetricMonoidal B := by
  have hS : ∀ (m : ℕ) K, IsWeakEquivalence
      (Pi.lift fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app K) := fun m K => by
    have : ∀ _ : Fin m, SSet.KanComplex ((B.obj (1 : ℕ)).obj K) := fun _ => hB _ K
    refine IsWeakEquivalence.of_comp_left (hi m K) ?_
    have e : (i.app m).app K ≫ (Pi.lift fun β : Fin m =>
        (B.map (SegalGamma.segalMorphism m β)).app K) =
        (Pi.lift fun β : Fin m => ((PBordGamma n d).map (SegalGamma.segalMorphism m β)).app K) ≫
          Limits.Pi.map fun _ : Fin m => (i.app (1 : ℕ)).app K :=
      Limits.Pi.hom_ext _ _ fun β => by simp
    rw [e]
    exact (isWeakEquivalence_pi_lift_segalMorphism n m K).comp
      (isWeakEquivalence_pi_map_of_kanComplex_target fun _ => hi _ K)
  have h₁ : IsNFoldSegal (B.obj (1 : ℕ)) := by
    let s : PBord n d ⟶ (PBordGamma n d).obj (1 : ℕ) :=
      { app := PBordGamma.single
        naturality := fun K K' g => by
          ext L p : 4
          rfl }
    have hs : ∀ K, IsIso (s.app K) := fun K =>
      ⟨PBordGamma.entry 0 _, PBordGamma.single_entry _, PBordGamma.entry_single _⟩
    exact isNFoldSegal_of_isWeakEquivalence_pBord (φ := s ≫ i.app (1 : ℕ))
      (fun K => (isWeakEquivalence_of_isIso (s.app K)).comp (hi _ K)) (hB _)
  exact ⟨fun m => (FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise
    (Pi.lift fun β : Fin m => B.map (SegalGamma.segalMorphism m β)) (hB m)
    (kanComplex_pi_obj _ fun _ => hB _) fun K =>
      (isWeakEquivalence_pi_lift_app_iff _ _ K).2 (hS m K)).2
        (HigherFusion.isNFoldSegal_power _ h₁ m), hS⟩

end AdditionalLemmas.PBordSegal
