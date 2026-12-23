import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.SquareRootDet
import Canon.ClassicalLanglands.BunDeformation
import Canon.DerivedGeometry.ClassifyingStack
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.HalfTwistedModule
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.RootSection
import Canon.LanglandsStatement.TwistedCohomology
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The vacuum coefficient: statement
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra SSet

namespace LanglandsStatement

open DerivedGeometry InfinityCat

/-- The vacuum coefficient.  Let `G` be a pinned connected reductive group; a pinned group `Ǧ`
of dual based root datum exists, with a classifying stack, and its local systems `LS` on the
curve form a derived stack.  Let `C` be a curve with a
square root `θ` of its canonical bundle and `p : Bun_N → Bun_G` the map from `Bun_{N,ρ(ω)}`.  The
line `det` pulls back as the square of a constant line, the value at `ρ(ω)` of the line `R` on
`Bun_T`; this square root lifts `p` to the gerbe, so `p^*` of a half-twisted crystal is a crystal
on `Bun_N`.  The coefficient `coeff F = Γ_dR(Bun_N, p^* F ⊗ χ^* e)[2 d]`, `d = dim Bun_N`, exists
and is linear over complexes, preserves colimits and is corepresented by a compact object, in the
sense that it is right adjoint to tensoring that object with complexes.  If `G` is a torus,
`Bun_N` is a point, it goes to the trivial bundle (a bundle with a section) and the coefficient is
pullback to that point.

Convention: the canonical square root is the constant line of the fibre of R at ρ(ω); that its square is the pullback of det is stated as an existence, and the claims on p^* and the coefficient are made for every such isomorphism.

Catalogue: qt-thm-w-gl-whittaker-coefficient
First proved or stated (we believe): Gaitsgory, Raskin (2024), Proof of the geometric Langlands conjecture I: construction of the functor [vacuum coefficient on half-twisted crystals]. -/
theorem vacuumCoefficient {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
      (∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C, IsRhoTorsor P.toBorelTorus θ F) ∧
      (∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
        IsExponentialCrystal e) ∧
      ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C),
        IsDetLine L → IsRhoTorsor P.toBorelTorus θ F →
        let N := bunUnipotentStack P.toBorelTorus C F
        let p : N.toBasedCategory ⥤ᵇ
            (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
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
              IsPullbackToPoint pStar coeff) :=
  sorry

end LanglandsStatement

end
