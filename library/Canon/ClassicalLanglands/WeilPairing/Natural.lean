import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.WeilPairing
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Natural isomorphisms between determinants of cohomology

Three kinds of families of isomorphisms, one for each scheme `S` over the field and each choice of
bundles on `X × S`, with the conditions that say that a family is natural in isomorphisms of the
bundles and commutes with base change in `S`: the multiplicativity isomorphisms of short exact
sequences, the duality isomorphisms `D(E) ≅ D(E^∨ ⊗ ω)`, and the isomorphisms relating `D(E ⊗ L)`
to the Weil pairing of `det E` and `L`.

## Main definitions

* `AlgebraicGeometry.weilPairingPullback`: the comparison of the Weil pairing with pullback.
* `AlgebraicGeometry.DetCohomology.IsNaturalMultiplicativity`.
* `AlgebraicGeometry.DetCohomology.IsNaturalDuality`.
* `AlgebraicGeometry.DetCohomology.IsNaturalTwist`.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

open DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

/-- The comparison of the Weil pairing with pullback along `φ : S' → S`, made of base change
identifications of the four determinants of cohomology in it. -/
def weilPairingPullback (φ : S' ⟶ S) {L M : (Total f S).Modules}
    {L' M' : (Total f S').Modules}
    (bLM : (pullback φ.left).obj (detCohomology f S (tensorObj L M)) ≅
      detCohomology f S' (tensorObj L' M'))
    (bL : (pullback φ.left).obj (detCohomology f S L) ≅ detCohomology f S' L')
    (bM : (pullback φ.left).obj (detCohomology f S M) ≅ detCohomology f S' M')
    (bO : (pullback φ.left).obj (detCohomology f S (structureModule (Total f S))) ≅
      detCohomology f S' (structureModule (Total f S'))) :
    (pullback φ.left).obj (weilPairing L M) ⟶ weilPairing L' M' :=
  tensorPullback φ.left _ _ ≫
    tensorMap
      (tensorPullback φ.left _ _ ≫
        tensorMap
          (tensorPullback φ.left _ _ ≫
            tensorMap bLM.hom (dualPullback φ.left _ ≫ dualMap bL.inv))
          (dualPullback φ.left _ ≫ dualMap bM.inv))
      bO.hom

end AlgebraicGeometry

namespace AlgebraicGeometry.DetCohomology

open Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Isomorphisms `D(E) ≅ D(E') ⊗ D(E'')`, one for each short exact sequence `E' → E → E''` of
vector bundles on each `X × S`, are natural if they commute with isomorphisms of sequences and
with the base change maps of the three determinants along each map `S' → S`.

See more: glc-i-construction-functor p.11
See more: standard notion (multiplicativity of the determinant of cohomology; Knudsen–Mumford) -/
def IsNaturalMultiplicativity
    (μ : ∀ (S : Over (Spec (.of k))) (T : ShortComplex (Limits.pullback f S.hom).Modules),
      T.ShortExact → T.X₁.IsVectorBundle → T.X₂.IsVectorBundle → T.X₃.IsVectorBundle →
      (detCohomology f S T.X₂ ≅
        tensorObj (detCohomology f S T.X₁) (detCohomology f S T.X₃))) : Prop :=
  (∀ S T T' h v₁ v₂ v₃ h' v₁' v₂' v₃' (e : T ≅ T'),
    detCohomologyMap (ShortComplex.π₂.mapIso e) ≫ (μ S T' h' v₁' v₂' v₃').hom =
      (μ S T h v₁ v₂ v₃).hom ≫ tensorMap (detCohomologyMap (ShortComplex.π₁.mapIso e))
        (detCohomologyMap (ShortComplex.π₃.mapIso e))) ∧
  ∀ S S' (φ : S' ⟶ S) T h v₁ v₂ v₃ h' v₁' v₂' v₃',
    ∃ (b₁ : _ ≅ _) (b₂ : _ ≅ _) (b₃ : _ ≅ _),
      IsDetBaseChange φ T.X₁ b₁.hom ∧ IsDetBaseChange φ T.X₂ b₂.hom ∧
      IsDetBaseChange φ T.X₃ b₃.hom ∧
      b₂.hom ≫ (μ S' (T.map (pullback (totalMap f φ))) h' v₁' v₂' v₃').hom =
        (pullback φ.left).map (μ S T h v₁ v₂ v₃).hom ≫ tensorPullback φ.left _ _ ≫
          tensorMap b₁.hom b₃.hom

/-- Isomorphisms `D(E) ≅ D(E^∨ ⊗ ω)`, one for each vector bundle `E` on each `X × S`, are natural
if they commute with isomorphisms of bundles and with the base change maps of the determinants
along each map `S' → S`.

See more: glc-i-construction-functor p.11
Convention: `ω` stands for any module `ω` on `X`, pulled back to `X × S`; for the duality it is the canonical bundle. -/
def IsNaturalDuality (ω : X.Modules)
    (ν : ∀ (S : Over (Spec (.of k))) (E : (Limits.pullback f S.hom).Modules), E.IsVectorBundle →
      (detCohomology f S E ≅ detCohomology f S (tensorObj (X := Limits.pullback f S.hom) (dual E)
        ((pullback (Limits.pullback.fst f S.hom)).obj ω)))) :
    Prop :=
  (∀ S E E' h h' (e : E ≅ E'),
    ∃ e' : _ ≅ _, e'.hom = tensorMap (dualMap e.inv) (𝟙 _) ∧
      detCohomologyMap e ≫ (ν S E' h').hom = (ν S E h).hom ≫ detCohomologyMap e') ∧
  ∀ S S' (φ : S' ⟶ S) E h h',
    ∃ (b : _ ≅ _) (b' : _ ≅ _),
      IsDetBaseChange φ E b.hom ∧
      IsDetBaseChangeTo φ (tensorObj (dual E) (fromCurve f S ω))
        (tensorPullback (totalMap f φ) _ _ ≫
          tensorMap (dualPullback (totalMap f φ) E) (fromCurvePullback φ _)) b'.hom ∧
      b.hom ≫ (ν S' ((pullback (totalMap f φ)).obj E) h').hom =
        (pullback φ.left).map (ν S E h).hom ≫ b'.hom

/-- Isomorphisms `D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)`, one for each bundle `E` of
rank `r` and line bundle `L` on each `X × S`, are natural if they commute with isomorphisms of
`E` and `L` and with the base change maps of the determinants along each map `S' → S`.

See more: glc-i-construction-functor p.11 -/
def IsNaturalTwist
    (τ : ∀ (S : Over (Spec (.of k))) (r : ℕ) (E L : (Limits.pullback f S.hom).Modules),
      IsLocallyFreeOfRank r E → IsInvertible L →
      (tensorObj (detCohomology f S (tensorObj (X := Limits.pullback f S.hom) E L))
          (tensorPower (detCohomology f S
            (SheafOfModules.unit (Limits.pullback f S.hom).ringCatSheaf)) r) ≅
        tensorObj (tensorObj (detCohomology f S E) (tensorPower (detCohomology f S L) r))
          (weilPairing (det (X := Limits.pullback f S.hom) E r) L))) : Prop :=
  (∀ S r E E' L L' h hL h' hL' (e : E ≅ E') (eL : L ≅ L'),
    tensorMap (detCohomologyMap (tensorMapIso e eL)) (𝟙 _) ≫ (τ S r E' L' h' hL').hom =
      (τ S r E L h hL).hom ≫
        tensorMap (tensorMap (detCohomologyMap e) (tensorPowerMap (detCohomologyMap eL) r))
          (weilPairingMap (detIso e r) eL)) ∧
  ∀ S S' (φ : S' ⟶ S) r E L h hL h' hL',
    ∃ (bEL : _ ≅ _) (bE : _ ≅ _) (bL : _ ≅ _) (bDL : _ ≅ _) (bD : _ ≅ _) (bO : _ ≅ _),
      IsDetBaseChangeTo φ (tensorObj E L) (tensorPullback (totalMap f φ) E L) bEL.hom ∧
      IsDetBaseChange φ E bE.hom ∧ IsDetBaseChange φ L bL.hom ∧
      IsDetBaseChangeTo φ (tensorObj (det E r) L)
        (tensorPullback (totalMap f φ) _ _ ≫
          tensorMap (detPullback (totalMap f φ) E r) (𝟙 _)) bDL.hom ∧
      IsDetBaseChangeTo φ (det E r) (detPullback (totalMap f φ) E r) bD.hom ∧
      IsDetBaseChangeTo φ (structureModule (Total f S)) (unitPullback (totalMap f φ)) bO.hom ∧
      (tensorPullback φ.left _ _ ≫
          tensorMap bEL.hom (tensorPowerPullback φ.left _ r ≫ tensorPowerMap bO.hom r)) ≫
        (τ S' r ((pullback (totalMap f φ)).obj E) ((pullback (totalMap f φ)).obj L) h' hL').hom =
      (pullback φ.left).map (τ S r E L h hL).hom ≫ tensorPullback φ.left _ _ ≫
        tensorMap
          (tensorPullback φ.left _ _ ≫
            tensorMap bE.hom (tensorPowerPullback φ.left _ r ≫ tensorPowerMap bL.hom r))
          (weilPairingPullback φ bDL bD bL bO)

end AlgebraicGeometry.DetCohomology
