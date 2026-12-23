import Canon.ClassicalLanglands.WeilPairing.Natural

/-!
# Scalars comparing determinants of cohomology of twists

For a bundle `E` of rank `r` and a line bundle `L` on `X × S`, resolutions over an affine open of
`S` of the six modules `E ⊗ L`, `O`, `E`, `L`, `det E ⊗ L` and `det E` trivialise both sides of
`D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)`. Such an isomorphism, natural in isomorphisms
and in `S`, amounts to one function for each such choice, with the laws stated here.

## Main definitions

* `AlgebraicGeometry.DetCohomology.TwistResolutions`.
* `AlgebraicGeometry.DetCohomology.IsTwistScalar`: the laws.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.DetCohomology

open Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))}

/-- Resolutions over one affine open of the six modules entering the formula for `D(E ⊗ L)`. -/
structure TwistResolutions (E L : (Total f S).Modules) (r : ℕ) (V : S.left.affineOpens) where
  /-- A resolution of `E ⊗ L`. -/
  twist : Resolution (tensorObj E L) V
  /-- A resolution of the structure sheaf. -/
  unit : Resolution (structureModule (Total f S)) V
  /-- A resolution of `E`. -/
  bundle : Resolution E V
  /-- A resolution of `L`. -/
  line : Resolution L V
  /-- A resolution of `det E ⊗ L`. -/
  detTwist : Resolution (tensorObj (det E r) L) V
  /-- A resolution of `det E`. -/
  det : Resolution (det E r) V

/-- The restrictions of six resolutions to a smaller affine open. -/
def TwistResolutions.restrict {E L : (Total f S).Modules} {r : ℕ} {V W : S.left.affineOpens}
    (a : TwistResolutions E L r V) (h : W.1 ≤ V.1) : TwistResolutions E L r W :=
  ⟨a.twist.restrict h, a.unit.restrict h, a.bundle.restrict h, a.line.restrict h,
    a.detTwist.restrict h, a.det.restrict h⟩

variable (f) in
/-- A scalar for every choice of six resolutions. -/
abbrev TwistScalar : Type (u + 1) :=
  ∀ (S : Over (Spec (.of k))) (r : ℕ) (E L : (Total f S).Modules),
    IsLocallyFreeOfRank r E → IsInvertible L →
    ∀ V : S.left.affineOpens, TwistResolutions E L r V → Γ(S.left, V.1)

/-- The laws of a family of scalars that defines a natural isomorphism
`D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)`: units that change with the resolutions as the
generators of the two sides do, commute with restriction, and are unchanged by isomorphisms of
the bundles and carried to one another by changes of base. -/
structure IsTwistScalar (θ : TwistScalar f) : Prop where
  isUnit : ∀ S r E L hE hL V a, IsUnit (θ S r E L hE hL V a)
  transition : ∀ S r E L hE hL V (a b : TwistResolutions E L r V) δEL δO δE δL δKL δK,
    IsTransition a.twist.toFrame b.twist.toFrame δEL →
    IsTransition a.unit.toFrame b.unit.toFrame δO →
    IsTransition a.bundle.toFrame b.bundle.toFrame δE →
    IsTransition a.line.toFrame b.line.toFrame δL →
    IsTransition a.detTwist.toFrame b.detTwist.toFrame δKL →
    IsTransition a.det.toFrame b.det.toFrame δK →
    θ S r E L hE hL V b * δEL * δO ^ r * δK * δL =
      θ S r E L hE hL V a * δE * δL ^ r * δKL * δO
  restrict : ∀ S r E L hE hL V W (a : TwistResolutions E L r V) (h : W.1 ≤ V.1),
    θ S r E L hE hL W (a.restrict h) = resFun h (θ S r E L hE hL V a)
  map : ∀ (S : Over (Spec (CommRingCat.of k))) (r : ℕ) (E E' L L' : (Total f S).Modules)
    hE hL hE' hL' (e : E ≅ E') (eL : L ≅ L') (V : S.left.affineOpens)
    (a : TwistResolutions E L r V) (b : TwistResolutions E' L' r V),
    b.twist.toFrame = a.twist.toFrame.map (tensorMap e.hom eL.hom) →
    b.unit.toFrame = a.unit.toFrame →
    b.bundle.toFrame = a.bundle.toFrame.map e.hom →
    b.line.toFrame = a.line.toFrame.map eL.hom →
    b.detTwist.toFrame = a.detTwist.toFrame.map (tensorMap (detMap e.hom r) eL.hom) →
    b.det.toFrame = a.det.toFrame.map (detMap e.hom r) →
    θ S r E' L' hE' hL' V b = θ S r E L hE hL V a
  pullback : ∀ (S S' : Over (Spec (CommRingCat.of k))) (φ : S' ⟶ S) (r : ℕ)
    (E L : (Total f S).Modules) hE hL hE' hL' (V : S.left.affineOpens) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    (a : TwistResolutions E L r V)
    (b : TwistResolutions ((Scheme.Modules.pullback (totalMap f φ)).obj E)
      ((Scheme.Modules.pullback (totalMap f φ)).obj L) r V'),
    b.twist.toFrame =
      (a.twist.toFrame.pullback φ h).map (tensorPullback (totalMap f φ) E L) →
    b.unit.toFrame = (a.unit.toFrame.pullback φ h).map (unitPullback (totalMap f φ)) →
    b.bundle.toFrame = a.bundle.toFrame.pullback φ h →
    b.line.toFrame = a.line.toFrame.pullback φ h →
    b.detTwist.toFrame = (a.detTwist.toFrame.pullback φ h).map
      (tensorPullback (totalMap f φ) (Scheme.Modules.det E r) L ≫
        tensorMap (detPullback (totalMap f φ) E r) (𝟙 _)) →
    b.det.toFrame = (a.det.toFrame.pullback φ h).map (detPullback (totalMap f φ) E r) →
    θ S' r _ _ hE' hL' V' b = φ.left.appLE V.1 V'.1 h (θ S r E L hE hL V a)

end AlgebraicGeometry.DetCohomology
