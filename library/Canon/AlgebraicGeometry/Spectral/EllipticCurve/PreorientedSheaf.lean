import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preorientation
import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preoriented

/-!
# The moduli stack of preoriented elliptic curves

The moduli stack of preoriented elliptic curves has the étale site of the classical moduli stack and
a sheaf `O⁰` of connective ring spectra with `π₀O⁰ = O`. The preorientation of the universal curve
gives a map `β : ω → π₂O⁰` from the invariant differentials. The sheaf of the moduli stack of
oriented elliptic curves is `O⁰[β⁻¹]`.

## Main definitions

* `AlgebraicGeometry.EllipticCurve.PreorientedSheaf`: the sheaf `O⁰` with its universal preoriented
  elliptic curve and the map `β`.
* `AlgebraicGeometry.EllipticCurve.PreorientedSheaf.Localization`: the sheaf `O⁰[β⁻¹]`.
-/

open CategoryTheory Limits Opposite DirectSum TopologicalSpace FurtherNotions FurtherTheory
  AlgebraicGeometry EllipticCurve

noncomputable section

namespace ComplementaryLemmas

namespace SpectralScheme

/-- The inclusion of the homotopy group `π_kA` into the graded ring `π_*A`. -/
def toHomotopyRing (A : CommutativeRingSpectrum) (k : ℤ) :
    Additive ((underlyingSpectrum.obj A).homotopyGroup k) →+ ⨁ k, HomotopyPiece A.obj k :=
  (of (HomotopyPiece A.obj) k).comp (homotopyGroupEquiv A k).toAddMonoidHom

/-- The map `φ : A → B` of ring spectra inverts the element `x` of `π_kA`: the ring `π_*B` is the
localisation of the graded ring `π_*A` at the powers of `x`.

See more: lurie-elliptic-survey p.14, lurie-elliptic-survey p.29 -/
def IsAway {A B : CommutativeRingSpectrum} (φ : A ⟶ B) {k : ℤ}
    (x : Additive ((underlyingSpectrum.obj A).homotopyGroup k)) : Prop :=
  let f := DirectSum.map (homotopyPieceMap φ)
  let y := toHomotopyRing A k x
  IsUnit (f y) ∧ (∀ b, ∃ n a, f a = f y ^ n * b) ∧ ∀ a, f a = 0 → ∃ n, y ^ n * a = 0

/-- The element `x` of `π₀(A^{S²}) ≅ π₀A ⊕ π₂A` lies in the second summand and is the element `b`
of `π₂A`, or in other words the product of `b` and the class of the sphere: there is a map `p` from
the cube `Iⁿ` to the space of maps from `S²` to `A_n` with class `x`, such that `b` is the class of
the map `(s, t) ↦ p(t)(s)` on `I² × Iⁿ`.

See more: lurie-elliptic-survey p.19 -/
def IsSphereMultiple {A : CommutativeRingSpectrum}
    (x : FurtherNotions.homotopyRing.obj ((mapsFrom twoSphere).obj A))
    (b : Additive ((underlyingSpectrum.obj A).homotopyGroup 2)) : Prop :=
  let B := (mapsFrom twoSphere).obj A
  ∃ (n : ℕ) (hn : 2 ≤ n) (p : GenLoop (Fin n) (B.obj.X n) (B.obj.base n))
    (q : GenLoop (Fin (2 + n)) (A.obj.X n) (A.obj.base n)), x = HomotopyRing.ofLoop rfl hn p ∧
      toHomotopyRing A 2 b = of _ 2 (HomotopyPiece.ofLoop (by push_cast; rfl) hn q) ∧
      ∀ s t, q (Fin.append s t) =
        ((evalMaps (L := twoSphere) (StableConjugation.cubeToSphere 1 s)).app A).hom.f n (p t)

end SpectralScheme

open SpectralScheme

namespace PreorientedCurve

/-- The function `g` on an open set `U` of the elliptic curve `E` that contains the zero section has
the invariant differential `ℓ` as its differential at zero: if `x` is a tangent vector at zero with
values in an `R`-algebra `S`, the value of `g` at `x` is `a + ℓ(x) ε` for some `a`.

See more: lurie-elliptic-survey p.19 -/
def IsDifferential {R : CommRingCat.{0}} (E : EllipticCurve R) {U : E.obj.right.left.Opens}
    (g : Γ(E.obj.right.left, U)) (ℓ : hodge E) : Prop :=
  ∀ (S : Under R) (x : E.lie S) (t : DualNumber S.right), x.1.app U g =
    (Spec (.of (DualNumber S.right))).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso _).inv t) → ℓ.1 S x = t.snd

/-- For a preoriented elliptic curve `E` over `A`, the element `b` of `π₂A` is the image `β(ℓ)` of
the invariant differential `ℓ`. It is found from a function `g` near the zero section with
differential `ℓ`: the preorientation pulls `g` back to the product of the class of the sphere and
`b`.

See more: lurie-elliptic-survey p.19, lurie-elliptic-survey p.29 -/
def IsBottClass (Y : PreorientedCurve) (ℓ : hodge (classical.obj Y).E)
    (b : Additive ((underlyingSpectrum.obj (base.obj Y).unop).homotopyGroup 2)) : Prop :=
  ∃ (W : Opens (Y.group.obj (lattice 1)).space)
    (g : FurtherNotions.homotopyRing.obj ((Y.group.obj (lattice 1)).space.presheaf.obj (op W)))
    (x : FurtherNotions.homotopyRing.obj ((mapsFrom twoSphere).obj (base.obj Y).unop)),
    (Opens.map Y.sphereMap.base).obj W = ⊤ ∧
    IsDifferential (classical.obj Y).E
      ((Y.group.obj (lattice 1)).shadow.comparison.c.app (op W) g) ℓ ∧
    FurtherNotions.homotopyRing.map (Y.sphereMap.c.app (op W)) g =
      FurtherNotions.homotopyRing.map ((mapsFrom twoSphere).map
        ((Y.group.obj (lattice 0)).space.presheaf.map (homOfLE le_top).op)) x ∧
    IsSphereMultiple x b

/-- The maps in a category of preoriented elliptic curves with additional structure whose maps of
ring spectra are stable equivalences. -/
abbrev equivalences {C : Type*} [Category* C] (F : C ⥤ PreorientedCurve) : MorphismProperty C :=
  TopologicalModularForms.stableEquivalences.op.inverseImage (F ⋙ base)

end PreorientedCurve

end ComplementaryLemmas

namespace AlgebraicGeometry.EllipticCurve

open ComplementaryLemmas SpectralScheme PreorientedCurve

/-- The sheaf `O⁰` of the moduli stack of preoriented elliptic curves, given by the universal
preoriented elliptic curve on the affine schemes that are étale over the classical moduli stack, and
the map `β` from the invariant differentials to `π₂O⁰` that comes from its preorientation.

See more: lurie-elliptic-survey p.29
Convention: the universal property is asked in the category of preoriented elliptic curves in which equivalences are inverted; the map `β` is given by its values, which the preorientation fixes, so only its additivity is written down. -/
structure PreorientedSheaf where
  /-- The universal preoriented elliptic curve. -/
  curve : EtaleSite.{0} ⥤ PreorientedCurve
  /-- The universal preoriented elliptic curve lies over the universal elliptic curve. -/
  iso : curve ⋙ classical ≅ ObjectProperty.ι _
  nonempty_isTerminal (X : EtaleSite.{0}) : Nonempty (IsTerminal
    ((equivalences (CostructuredArrow.proj classical X.obj)).Q.obj (.mk (iso.hom.app X))))
  /-- The map from the invariant differentials to `π₂O⁰`. -/
  beta (X : EtaleSite.{0}) : hodge X.obj.E →+
    Additive ((underlyingSpectrum.obj (base.obj (curve.obj X)).unop).homotopyGroup 2)
  isBottClass_beta (X : EtaleSite.{0}) (ℓ : hodge X.obj.E) :
    IsBottClass (curve.obj X) (hodgeMap (iso.hom.app X) ℓ) (beta X ℓ)

/-- The affine schemes, étale over the moduli stack of elliptic curves, on which the line bundle `ω`
of invariant differentials is free. -/
def IsHodgeFree : ObjectProperty EtaleSite.{0} :=
  fun X => ∃ ℓ : hodge X.obj.E, Function.Bijective (fun r : X.obj.R => r • ℓ)

/-- The sheaf `O = O⁰[β⁻¹]` of ring spectra on the moduli stack of elliptic curves.

See more: lurie-elliptic-survey p.29
Convention: a sheaf is given by its values on the affine schemes over which `ω` is free. -/
structure PreorientedSheaf.Localization (S : PreorientedSheaf) where
  /-- The ring spectra `O(X)`. -/
  sheaf : IsHodgeFree.FullSubcategoryᵒᵖ ⥤ CommutativeRingSpectrum
  /-- The maps `O⁰(X) → O(X)`. -/
  map : IsHodgeFree.ι.op ⋙ (S.curve ⋙ base).leftOp ⟶ sheaf
  isAway_map (X : IsHodgeFree.FullSubcategory) (ℓ : hodge X.obj.obj.E) :
    Function.Bijective (fun r : X.obj.obj.R => r • ℓ) →
      IsAway (map.app (op X)) (S.beta X.obj ℓ)

end AlgebraicGeometry.EllipticCurve
