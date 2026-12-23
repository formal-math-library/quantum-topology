import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.GenerationInputs
import Canon.DerivedGeometry.SupportConditions.Proofs.LevelOrthogonality
import Canon.DerivedGeometry.SupportConditions.Statements

/-!
# Support conditions on global complete intersection stacks: proof

The stack of a section of a smooth separated schematic map is quasi-smooth and has an affine atlas
with charts at which the values of the supported coherent sheaves generate.  Twists by the
coherent systems of functions on the levels of the atlas give orthogonality at the first level, so
ind-coherent sheaves with prescribed support are the Ind-completion of the supported coherent
sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

/-- **Support conditions on global complete intersection stacks.**

Route: Arinkin–Gaitsgory, Corollary 9.2.8, rests on compact generation (Corollary 9.2.7) and on
coherent sheaves being the compact ind-coherent ones.  That supported coherent sheaves restrict to
compact sections is `isCardinalCompact_of_semiLevels`; that no others are compact rests on the
splitting of their idempotents, `isIdempotentComplete_hoFunctor_supportedCoherent`.  Compact
generation is detection from the charts, `detects_zero_of_chart_atlas`, fed by generation on Koszul
charts of the section (`exists_generationInputs`, `ProductDatum.exists_chartsGenerate`), in the role
of the affine case Corollary 5.3.5, and by twists with coherent functions pushed from the atlas
(`LanglandsSpectral.isOrthogonalModule_of_initial_level`).  The criterion for an Ind-completion
with descent along the levels of the atlas, in place of the reduction to affines by Lemma 8.4.15,
is `exists_isIndCompletion_of_charts`.
Departure: sheaves are coCartesian sections over the smooth affines, of the family of ind-coherent
modules of `exists_isFibrewiseIndCompletion_supportedModules`.  Neither the action of Hochschild
cochains of Lemma 9.2.6 nor the right adjoint of the inclusion into all ind-coherent sheaves is
used; the equivariant graded modules of the proof of Corollary 9.2.7 enter by their Koszul duals,
which push to supported coherent sheaves (`exists_supportedSheaf_of_stage`). -/
theorem indCoh_support_conditions_proved {k : Type u} [Field k] [CharZero k] (X U V : Prestack k)
    (hstacks : ∀ Z : Prestack k, Z = X ∨ Z = U ∨ Z = V → IsArtinStack Z ∧
      IsLocallyAlmostOfFiniteType Z ∧
        ∃ u : PUnit.{u + 2} → Z.points _⦋0⦌, IsSmoothAtlas Z u)
    (hX : IsSmoothStack X) (hU : IsSmoothStack U) (f : V ⟶ X) (hf : IsSmoothSchematic f)
    (hfsep : IsSeparatedMap f) (s : X ⟶ V)
    (hs : AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ f)) (𝟙 X.points))
    (g : U ⟶ V) (Y : Prestack k) (hY : Y.obj = pathFibreProduct s.hom g.hom)
    (N : SupportCondition Y) (hN : IsConicalSupportCondition Y N) :
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ ∧
          ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
            ∃ a, Nonempty (SSet.hoObj (Θ.app (op ⦋0⦌) a) ≅ SSet.hoObj x) := by
  have hA := isQuasiSmoothStack_of_section X U V hstacks hX hU f hf hfsep s hs g Y hY
  obtain rfl : Y = fibreProduct s g := ObjectProperty.FullSubcategory.ext hY
  have hΔ := (isArtinStack_fibreProduct s g (hstacks X (.inl rfl)).1 (hstacks U (.inr (.inl rfl))).1
    (hstacks V (.inr (.inr rfl))).1).2.1
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.2
  have := quasicategory_of_leftFibrations V.2
  have := quasicategory_of_leftFibrations U.2
  obtain ⟨_, _, _, m, K, D, Φ, P, u₀, bd, yc, fc, φ, hbd, hatlas, hφ, hcover, hgen⟩ :=
    exists_generationInputs hstacks hX hU hf hfsep hs g hN
  exact exists_isIndCompletion_of_charts hA hΔ hN u₀ hatlas yc fc φ hφ hcover hgen
    fun L j R d _ hL₁ hLd hj _ ρ hρ hdesc Z q i hi _ _ _ _ Θ hΘ hres F hF G hG x₀ hx₀ M hM =>
      LanglandsSpectral.isOrthogonalModule_of_initial_level hA hN (fibreProduct.snd s g) P.lU
        D.smooth_w D.smooth_C bd hbd L j hL₁ hLd hj ρ hρ hdesc hi hΘ hres hF hG x₀ hx₀ M hM

end DerivedGeometry.Prestack
