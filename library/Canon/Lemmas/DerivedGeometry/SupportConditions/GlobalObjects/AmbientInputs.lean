import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.AmbientLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelAdmissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevels

/-!
# The ambient inputs of the levels of an atlas

A smooth point of `U` with smooth algebra and strict levels, and levels of a universal point of
`Y` over it that a diagram of smooth dg points presents, give ambient levels: smooth algebras
with an admissible nerve, flat models over the algebras of the diagram and pushouts in degree
zero.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `DerivedGeometry.SupportConditions.exists_ambientInputs`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex InjectiveIndex injectiveMaps singleton onePoint
  IsLevelDiagram pointIndex pointIndexHom)
open DerivedGeometry.Prestack (smoothPoints dgPoints)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

/-- **The ambient inputs.** -/
theorem exists_ambientInputs (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y U : Prestack k}
    [Quasicategory Y.points] [Quasicategory U.points] (G : Y ⟶ U)
    {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {C : CommAlgCat.{u} k} {w : U.points _⦋0⦌} (S₀ : StrictLevels Φ' U C w)
    (hw : Prestack.IsSmoothPoint U w) (hC : Algebra.Smooth k C)
    {LY : nerve SmallIndex.{u} ⟶ Y.points} (hY : IsLevelDiagram LY)
    (e : Edge (S₀.L.app (op ⦋0⦌) onePoint) ((LY ≫ Prestack.Hom.points G).app (op ⦋0⦌) onePoint))
    (hex : ∀ (y : Y.points _⦋0⦌)
      (d : Edge (S₀.L.app (op ⦋0⦌) onePoint) ((Prestack.Hom.points G).app (op ⦋0⦌) y)),
      ∃ g : Edge (LY.app (op ⦋0⦌) onePoint) y,
        homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points G)).toTruncated =
          homMk d.toTruncated)
    (huniq : ∀ (y : Y.points _⦋0⦌) (g g' : Edge (LY.app (op ⦋0⦌) onePoint) y),
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points G)).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points G)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
    (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ LY)
      (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y))
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}}
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
      R.obj S ≃+* CommDGAlgCat.zeroHomology (Prestack.levelAlgebra j (pointIndex S)).1)
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g)
      (φ : (Prestack.levelAlgebra j (pointIndex S)).1 ⟶
        (Prestack.levelAlgebra j (pointIndex T)).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
          (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
        ∀ c, ρ T (R.map g c) = CommDGAlgCat.zeroHomologyMap φ (ρ S c)) :
    ∃ (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) (d : ℕ)
      (_ : IsAdmissible (levelNerve (AsSmall.up ⋙ r)) d) (_ : ∀ S, Algebra.Smooth k (r.obj S))
      (F : InjectiveIndex.{u} ⥤ SemifreeAlgebraMaps k)
      (π : F ⋙ inducedFunctor _ ⟶
        (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙ degreeZeroAlgebras k)
      (_ : ∀ s, IsHomologyBijective (π.app s))
      (_ : ∀ {a b : InjectiveIndex.{u}} (θ : a ⟶ b), CommDGAlgCat.IsFlatMap (F.map θ).hom)
      (H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
      (_ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))
      (_ : ι₁ ≫ H = (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)
      (τ : ∀ (S : FintypeCat.{0}) [Nonempty S],
        (levelNerve (AsSmall.up ⋙ r)).obj S →+* R.obj S),
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
        IsPushout ((levelNerve (AsSmall.up ⋙ r)).map g) (CommRingCat.ofHom (τ S))
          (CommRingCat.ofHom (τ T)) (R.map g)) ∧
      ∀ (S : FintypeCat.{0}) [hS : Nonempty S]
        (ψ : (F.obj (pointIndex S)).1 ⟶ (Prestack.levelAlgebra j (pointIndex S)).1),
        SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (pointIndex S))) (𝟙 Δ[1]) ≫ H) =
          (algebraEdge ψ).edge →
        ∀ z : CommDGAlgCat.zeroCycles (F.obj (pointIndex S)).1, ∀ c,
          (show (r.obj (AsSmall.up.obj ⟨S, hS⟩) : Type u) from
              (π.app (pointIndex S)).hom.toAlgHom z.1) =
              (levelObjIso (AsSmall.up ⋙ r) S hS).hom.hom c →
            CommDGAlgCat.zeroHomologyMap ψ (CommDGAlgCat.toZeroHomology _ z) =
              ρ S (τ S c) := by
  have h₁ : Algebra.Smooth k ((componentAlgebras (S₀.L ≫ U.proj)).obj singleton) :=
    hC.of_equiv (CommAlgCat.algEquivOfIso S₀.iso).symm
  obtain ⟨d, hd⟩ :=
    exists_isAdmissible_componentAlgebras S₀.isLevel S₀.tuple hw
      (inferInstanceAs (Algebra.FiniteType k _))
  obtain ⟨H, h₀, h₁', τ, hτ, hτH⟩ :=
    exists_ambientLevels hT G hY S₀.isLevel e S₀.truncated j hj hex huniq ρ hρ
  exact ⟨componentAlgebras (S₀.L ≫ U.proj), d, hd,
    smooth_componentAlgebras_obj S₀.isLevel S₀.tuple hw h₁,
    levelModels (componentAlgebras (S₀.L ≫ U.proj)),
    levelModelsProj (componentAlgebras (S₀.L ≫ U.proj)),
    isHomologyBijective_levelModelsProj (componentAlgebras (S₀.L ≫ U.proj)),
    isFlatMap_levelModels_map (componentAlgebras (S₀.L ≫ U.proj)) fun θ =>
      (smooth_componentAlgebras_map S₀.isLevel S₀.tuple hw θ.hom θ.property).flat,
    H, h₀, h₁', τ, hτ, hτH⟩

end DerivedGeometry.SupportConditions
