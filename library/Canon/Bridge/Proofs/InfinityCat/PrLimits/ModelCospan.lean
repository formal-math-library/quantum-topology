import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PrLDuality.RightMapTerminalArrows
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection

/-!
# Isofibrant models of morphisms of `PrR`

An accessible functor preserving small limits between presentable infinity-categories has a left
adjoint, so it factors exactly as an equivalence followed by the isofibration of the objects of
the terminal arrows of that left adjoint.

## Main results

* `InfinityCat.IsRightMap.exists_leftAdjoint`, `InfinityCat.IsRightMap.exists_isEquivalence_lift`.

See more: Lurie, *Higher topos theory*, Corollary 5.5.2.9.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B : SSet.{u}} [Quasicategory X] [Quasicategory B] {g : X ⟶ B}

/-- A morphism of `PrR` has a left adjoint, which preserves small colimits. -/
theorem IsRightMap.exists_leftAdjoint (hB : IsPresentable.{w} B) (hX : IsPresentable.{w} X)
    (hg : IsRightMap.{w} g) :
    ∃ f : B ⟶ X, SSet.PreservesSmallColimits.{w} f ∧
      Nonempty (Adjunction
        (ObjectProperty.homMk f : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g)) := by
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  obtain ⟨s, -, hadj⟩ :=
    exists_section_terminalPart (hasTerminalArrows_op_of_isRightMap hB hX hg)
  obtain ⟨f, hf⟩ : ∃ f : B ⟶ X, opFunctor.map f =
      s ≫ (terminalPart (opFunctor.map g)).ι ≫ arrowsFrom.base (opFunctor.map g) :=
    ⟨opEquivalence.fullyFaithfulFunctor.preimage _,
      opEquivalence.fullyFaithfulFunctor.map_preimage _⟩
  rw [← hf] at hadj
  obtain ⟨adj⟩ := (nonempty_adjunction_qcatOpMap_iff
    (F := (ObjectProperty.homMk f : (⟨B, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨X, inferInstance⟩))
    (G := ObjectProperty.homMk g)).1 hadj
  exact ⟨f, (preservesSmallColimits_iff f).2 fun _ _ _ _ hh => adj.isColimitCocone_comp hh, ⟨adj⟩⟩

/-- **A morphism of `PrR` is exactly an equivalence followed by the objects of the terminal
arrows of a cocontinuous functor.** -/
theorem IsRightMap.exists_isEquivalence_lift (hB : IsPresentable.{w} B) (hX : IsPresentable.{w} X)
    (hg : IsRightMap.{w} g) :
    ∃ f : B ⟶ X, SSet.PreservesSmallColimits.{w} f ∧ HasTerminalArrows f ∧
      ∃ s : X ⟶ (terminalPart f : SSet.{u}), IsEquivalence s ∧
        s ≫ (terminalPart f).ι ≫ arrowsFrom.base f = g := by
  obtain ⟨f, hf, ⟨adj⟩⟩ := hg.exists_leftAdjoint hB hX
  have hex := hasTerminalArrows_of_preservesSmallColimits hB hX hf
  obtain ⟨s, hs, ⟨adj'⟩⟩ := exists_section_terminalPart hex
  obtain ⟨H, h₀, h₁, hH⟩ := adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl f)
  obtain ⟨K, k₀, kr, hK⟩ :=
    (isIsofibration_terminalPart_base hex).exists_lift_transformation s H h₀.symm hH
  have hπ : IsEquivalence ((terminalPart f).ι ≫ arrowsFrom.π f) :=
    isEquivalence_of_trivialFibration _ (hasLiftingProperty_terminalPart_π hex)
  have hse : IsEquivalence s := hπ.of_comp_right (hs.symm ▸ isEquivalence_of_isIso (𝟙 X))
  refine ⟨f, hf, hex, ι₁ ≫ K, hse.of_areNaturallyEquivalent ⟨K, k₀, rfl, hK⟩, ?_⟩
  rw [Category.assoc, kr]
  exact h₁

end InfinityCat
