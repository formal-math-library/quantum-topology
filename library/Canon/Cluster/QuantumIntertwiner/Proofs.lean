/-
Proof of the projective unitary representation of the saturated modular groupoid.
-/
import Canon.Cluster.QuantumIntertwiner.Statements
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid
import Canon.Lemmas.Cluster.QuantumIntertwiner.Representation
import Canon.Lemmas.Cluster.SaturatedMorphism.PolygonInverse

/-!
# Proof of the projective unitary representation of the saturated modular groupoid
-/

noncomputable section

namespace Cluster

open CategoryTheory QuantumTeichmuller

universe u

attribute [local instance] FintypeCat.fintype

/-- The intertwiners give a projective unitary representation of the saturated modular groupoid.

Route: in the Schrödinger realisation each mutation operator is a function of two commuting
generators times a linear symplectic change of variables, so it is unitary
(`Cluster.norm_quantumIntertwiner_apply`, `Cluster.bijective_quantumIntertwiner`). As in the source
(Theorem 5.5) the representation follows from the relations of the `(h + 2)`-gons
(`Cluster.exists_phase_of_map_eq`). The operator of such a polygon is computed
(`QuantumTeichmuller.doubleGon`): the inversion formula of the quantum dilogarithm allows either
sign of the monomial part; with the signs `+, +, -, …, -` (or their opposites) the linear parts
compose to the relabelling and the dilogarithms cancel by the operator pentagon and its folded
forms (`QuantumTeichmuller.generatorProd_gon`), and Schur's lemma for the irreducible Schrödinger
system leaves a phase (`Cluster.RationalFeed.schur_doubleSystem`). The relation for the sign `+p`
follows from that for `-p` by inverting and conjugating by the mutation
(`Cluster.IsPolygonWalk.map_eq_id_of_abs`).

Departure: the source takes the relations of the polygons from those of the quantum cluster spaces
(Theorem 3.3) and from the action of functions on the Schwartz spaces (Theorem 5.4). Neither is
used here. -/
theorem saturatedModularGroupoid_projective_unitary_representation_proved {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ (f g : Σ I : FintypeCat.{u}, RationalFeed I) (c : IndexedFeed.Transformation f g),
        Function.Bijective (quantumIntertwiner ħ c) ∧
          ∀ h, ‖quantumIntertwiner ħ c h‖ = ‖h‖) ∧
      (∀ (I : FintypeCat.{u}) [DecidableEq I] (f : RationalFeed I) (i j : I) (p : Fin 4),
        i ≠ j → f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i) → |f.ε i j| = ((p : ℕ) : ℤ) →
          (∃ w : IndexedFeed.Transformation (⟨I, f⟩ : Σ I : FintypeCat.{u}, RationalFeed I)
              ⟨I, f⟩,
            IsPolygonTransformation i j p f f w) ∧
          ∀ w : IndexedFeed.Transformation (⟨I, f⟩ : Σ I : FintypeCat.{u}, RationalFeed I)
              ⟨I, f⟩,
            IsPolygonTransformation i j p f f w →
              ∃ c : Circle, quantumIntertwiner ħ w = (c : ℂ) • ContinuousLinearMap.id ℂ _) ∧
      (∀ (f g : Σ I : FintypeCat.{u}, RationalFeed I)
        (c c' : IndexedFeed.Transformation f g),
        IsSameMorphism c c' →
          ∃ l : Circle, quantumIntertwiner ħ c = (l : ℂ) • quantumIntertwiner ħ c') ∧
      (∀ (f g h : Σ I : FintypeCat.{u}, RationalFeed I) (c₁ : IndexedFeed.Transformation f g)
        (c₂ : IndexedFeed.Transformation g h) (c : IndexedFeed.Transformation f h),
        IsSameMorphism c (c₁.comp c₂) →
          ∃ l : Circle, quantumIntertwiner ħ c =
            (l : ℂ) • (quantumIntertwiner ħ c₁ ∘L quantumIntertwiner ħ c₂)) ∧
      ∀ i : Σ I : FintypeCat.{u}, RationalFeed I,
        ∃ ρ : saturatedModularGroup i → unitary (IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i),
          Representation.IsProjectiveUnitary ρ ∧
            ∀ x : saturatedModularGroup i,
              (∃ c : IndexedFeed.Transformation i i, RepresentsInverse c x) ∧
              ∀ c : IndexedFeed.Transformation i i, RepresentsInverse c x →
                ∃ l : Circle,
                  (ρ x : IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i) =
                    (l : ℂ) • quantumIntertwiner ħ c := by
  have hcomp : ∀ (f g h : IndexedFeed.{u}) (c₁ : Quiver.Path f g) (c₂ : Quiver.Path g h)
      (c : Quiver.Path f h), IsSameMorphism c (c₁.comp c₂) →
        ∃ l : Circle, quantumIntertwiner ħ c =
          (l : ℂ) • (quantumIntertwiner ħ c₁ ∘L quantumIntertwiner ħ c₂) := by
    intro f g h c₁ c₂ c e
    obtain ⟨l, hl⟩ := exists_phase_of_map_eq hħ e
    exact ⟨l, by rw [hl, quantumIntertwiner_comp]⟩
  refine ⟨fun f g c => ⟨bijective_quantumIntertwiner hħ c, norm_quantumIntertwiner_apply hħ c⟩,
    ?_, fun f g c c' e => exists_phase_of_map_eq hħ e, hcomp, fun i => ?_⟩
  · intro I _ f i j p hij h1 h2
    refine ⟨?_, fun w hw => ?_⟩
    · obtain ⟨g, w, hw⟩ := exists_isPolygonWalk i j (gonLength p) f
      obtain ⟨s, hs, hsp⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f.ε i j = s * ((p : ℕ) : ℤ) := by
        rcases eq_or_eq_neg_of_abs_eq h2 with h | h
        · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
        · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
      obtain ⟨rfl, -⟩ := hw.exists_phase hħ (isGonPair_of_saturated f hij p h1 hs hsp)
      rw [gonLength_eq p] at hw
      exact ⟨w, hij, h1, h2, hw⟩
    · have e := (hw.2.2.2.map_eq_id_of_abs p hw.2.1 hw.2.2.1).trans
        (CategoryTheory.Functor.map_id _ _).symm
      exact exists_phase_of_map_eq hħ (c' := Quiver.Path.nil) e
  · obtain ⟨ρ, hρ, hρc⟩ := exists_isProjectiveUnitary_quantumIntertwiner hħ i
    exact ⟨ρ, hρ, fun x => ⟨(Quotient.functor SaturatedRel.{u}).map_surjective
      (X := (Paths.of IndexedFeed.{u}).obj i) (Y := (Paths.of IndexedFeed.{u}).obj i) x.inv.hom,
      hρc x⟩⟩

end Cluster
