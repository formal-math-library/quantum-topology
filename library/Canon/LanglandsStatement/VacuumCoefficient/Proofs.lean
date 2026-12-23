-- The statement is imported first: both types then find their instances in the same order.
import Canon.LanglandsStatement.VacuumCoefficient.Statements
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.ClassicalLanglands.Pinning.Proofs
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.Assembly
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientOfShriek
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe

/-!
# Proof of the statement on the vacuum coefficient

The statement file is imported first, so that instances are found in the same order here as there.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra SSet

namespace LanglandsStatement

open DerivedGeometry InfinityCat

/-- **The claims on the vacuum coefficient**, without the setting on the dual side.

Route: the line `det` and `ρ(ω)` are `exists_isDetLine` and `exists_isRhoTorsor`; the square root on
`Bun_{N,ρ(ω)}` is `exists_constant_root_detLine`, from the square root of the determinant's pullback
to `Bun_B` (`squareRoot_determinant_bunInduced`); the character is `exists_isExtensionCharacter`,
the dimension of `Bun_{N,ρ(ω)}` is `exists_isSmoothOfDimension_bunFixedTorus`, the exponential
crystal `exists_isExponentialCrystal`.  For a torus `Bun_N` is a point
(`isEquivalence_bunUnipotentStack`), goes to the trivial bundle (`exists_section_groupPoint`), and
the coefficient is pullback to it (`isPullbackToPoint_of_injective_torus`).  The source quotes that
`p_!` is defined on the holonomic `χ^* e`.  Departure: in place of six operations for holonomic
modules, `Bun_{N,ρ(ω)}` is presented by an affine space, and the universal arrow from a crystal with
unit values there to pullback from the gerbe over `Bun_G` is glued along smooth charts from shriek
images and their smooth base change for algebras with coordinates, passing to retracts
(`exists_isUniversalArrow_deRhamMap_gerbeBun`); existence, linearity, preservation of colimits and
compactness then follow by descent along the atlas and the untwisting by the exponential
(`coefficient_clauses_of_shriek`). -/
theorem vacuum_coefficient_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
        IsDetLine L) ∧
      (∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
          (Spec (CommRingCat.of k))) C, IsRhoTorsor P.toBorelTorus θ F) ∧
      (∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
        IsExponentialCrystal e) ∧
      ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
            (Spec (CommRingCat.of k))) C),
        IsDetLine L → IsRhoTorsor P.toBorelTorus θ F →
        let N := bunUnipotentStack P.toBorelTorus C F
        let p : N.toBasedCategory ⥤ᵇ
            (bunStack C
                ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus C F
        let R : (Spec (CommRingCat.of k)).Modules :=
          (P.toBorelTorus.radicalDet C θ).obj (Bun.ofTorsor F)
        (∃ χ, IsExtensionCharacter P F χ) ∧
        (∃ d : ℤ, (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
          (F := F)).IsSmoothOfDimension d) ∧
        (∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
          (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
            τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
          Nonempty (StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))) ∧
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))
          (χ : N.toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsExtensionCharacter P F χ → IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
            (F := F)).IsSmoothOfDimension d →
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e
          (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff ∧
            SSet.PreservesSmallColimits.{u} coeff ∧
            IsCompactlyCorepresented coeff ∧
            (Function.Injective P.torus →
              N.p.IsEquivalence ∧
              (∀ a : N.obj,
                let b : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
                  p.obj a
                ∃ σ : C ⊗ (algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ b.torsor.tot,
                  σ ≫ b.torsor.proj = 𝟙 _) ∧
              IsPullbackToPoint pStar coeff) :=
  vacuum_coefficient_of_coefficient hG P C θ hθ hθω (exists_isExponentialCrystal (k := k))
    (coefficient_clauses_of_shriek hG P C θ (exists_isUniversalArrow_deRhamMap_gerbeBun hG C))

/-- **The vacuum coefficient.**

Route: the dual pinned group is `pinnedReductiveGroups_basedRootDatum_proved`, its classifying
stack `exists_isUniversalMapTo_isDerivedStack`, and its local systems form a derived stack by
`isDerivedStack_mappingFibration_of_isEquivalence`; every other claim is
`vacuum_coefficient_proved`, with the route and departures given there. -/
theorem vacuumCoefficient_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd)
        (Pd : Pinning k Hd (Module.Dual ℤ X)),
        HopfAlgebra.IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd) ∧ P.IsDual Pd ∧
        ∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
          IsClassifyingStack k Hd η ∧ IsDerivedStack (localSystems C BG).obj) ∧
      (∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
        IsDetLine L) ∧
      (∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
          (Spec (CommRingCat.of k))) C, IsRhoTorsor P.toBorelTorus θ F) ∧
      (∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
        IsExponentialCrystal e) ∧
      ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
            (Spec (CommRingCat.of k))) C),
        IsDetLine L → IsRhoTorsor P.toBorelTorus θ F →
        let N := bunUnipotentStack P.toBorelTorus C F
        let p : N.toBasedCategory ⥤ᵇ
            (bunStack C
                ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus C F
        let R : (Spec (CommRingCat.of k)).Modules :=
          (P.toBorelTorus.radicalDet C θ).obj (Bun.ofTorsor F)
        (∃ χ, IsExtensionCharacter P F χ) ∧
        (∃ d : ℤ, (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
          (F := F)).IsSmoothOfDimension d) ∧
        (∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
          (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
            τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
          Nonempty (StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))) ∧
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p))
          (χ : N.toBasedCategory ⥤ᵇ (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsExtensionCharacter P F χ → IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := C)
            (F := F)).IsSmoothOfDimension d →
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e
          (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff ∧
            SSet.PreservesSmallColimits.{u} coeff ∧
            IsCompactlyCorepresented coeff ∧
            (Function.Injective P.torus →
              N.p.IsEquivalence ∧
              (∀ a : N.obj,
                let b : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
                  p.obj a
                IsSplitEpi b.torsor.proj) ∧
              IsPullbackToPoint pStar coeff) := by
  obtain ⟨-, -, Hd, _, _, hd, hdc, Pd, hdual, -⟩ :=
    (pinnedReductiveGroups_basedRootDatum_proved k).2.2.2 H X P hG inferInstance
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k Hd)
  obtain ⟨hL, hF, he, hall⟩ := vacuum_coefficient_proved hG P C θ hθ hθω
  refine ⟨⟨Hd, _, _, Pd, hd, hdc, hdual, ⟨W, hη.1⟩, η, hη,
      isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k)
        (schemeDeRham C).property hη.2.1⟩, hL, hF, he, fun L F h₁ h₂ => ?_⟩
  obtain ⟨hχ, hd', hV, hcoeff⟩ := hall L F h₁ h₂
  refine ⟨hχ, hd', hV, fun V _ i χ e d h₃ h₄ h₅ => ?_⟩
  obtain ⟨hex, hclauses⟩ := hcoeff V i χ e d h₃ h₄ h₅
  refine ⟨hex, fun coeff hc => ?_⟩
  obtain ⟨hlin, hcolim, hrep, htorus⟩ := hclauses coeff hc
  exact ⟨hlin, hcolim, hrep, fun hinj => ⟨(htorus hinj).1,
    fun a => let ⟨σ, hσ⟩ := (htorus hinj).2.1 a; IsSplitEpi.mk' ⟨σ, hσ⟩, (htorus hinj).2.2⟩⟩

end LanglandsStatement

end
