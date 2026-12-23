import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Torsor.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

noncomputable section

universe v u₁ u₂ u₃ u₄

/-- The map `R((t)) → R'((t))` of `k`-algebras induced by `f : R → R'` on coefficients.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def LaurentSeries.mapAlgHom {k R R' : Type*} [CommRing k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (f : R →ₐ[k] R') : LaurentSeries R →ₐ[k] LaurentSeries R' where
  toFun x := x.map (f : R →+* R')
  map_one' := HahnSeries.map_one (f : R →+* R').toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (f : R →+* R').toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (f : R →+* R').toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (f : R →+* R').toAddMonoidHom
  commutes' r := by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply, ← f.commutes r]
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.map_C (Γ := ℤ) (algebraMap k R r) (f : R →+* R')

namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type u₁) [CommRing k] (H : Type u₂) [CommRing H] [HopfAlgebra k H]

/-- A *trivial* `G`-torsor `E` on the disc `D = Spec R[[t]]`, recorded by its trivialisations: the set
`Triv` of those over `D`, on which `G(R[[t]])` acts simply transitively by post-composition, the set
`GenTriv` of those over the punctured disc `D*`, on which `G(R((t)))` does, and the restriction from
the first to the second, equivariant along `G(R[[t]]) → G(R((t)))`.

The source takes any `G`-torsor on `D`, a scheme over `D` which for most `R`
need not be trivial.  Here there is no scheme over `D`, any two sets with such actions and such a map
will do, and `Triv` is never empty, so that a torsor without trivialisation is left out.  The notion
of the source is `AlgebraicGeometry.SchemeTorsor` over `AlgebraicGeometry.discOver k R`, restricted
to the punctured disc along `AlgebraicGeometry.puncturedDiscInclusion k R`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
structure DiscTorsor (R : Type*) [CommRing R] [Algebra k R] where
  /-- The trivialisations `E ≅ E⁰` over `D`. -/
  Triv : Type v
  /-- The trivialisations `E|_{D*} ≅ E⁰|_{D*}` over the punctured disc. -/
  GenTriv : Type v
  /-- `G(O) = Aut(E⁰)` acts simply transitively on trivialisations by post-composition. -/
  [torsorTriv : Torsor (ArcGroup k H R) Triv]
  /-- `G(F) = Aut(E⁰|_{D*})` acts simply transitively on generic trivialisations. -/
  [torsorGenTriv : Torsor (LoopGroup k H R) GenTriv]
  /-- Restriction of a trivialisation over `D` to `D*`. -/
  restrict : Triv → GenTriv
  /-- Restriction commutes with post-composition by `G(O) ⊆ G(F)`. -/
  restrict_smul : ∀ (g : ArcGroup k H R) (φ : Triv),
    restrict (g • φ) = ArcGroup.toLoopGroup k H R g • restrict φ

/-- Base change `G(R[[t]]) → G(R'[[t]])` of arcs along a `k`-algebra map `R → R'`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def ArcGroup.map {R R' : Type*} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') : ArcGroup k H R →* ArcGroup k H R' :=
  pointsMap k H (PowerSeries.mapAlgHom φ)

/-- Base change `G(R((t))) → G(R'((t)))` of loops along a `k`-algebra map `R → R'`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def LoopGroup.map {R R' : Type*} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') : LoopGroup k H R →* LoopGroup k H R' :=
  pointsMap k H (LaurentSeries.mapAlgHom φ)

namespace DiscTorsor

attribute [instance] torsorTriv torsorGenTriv

section Induced

variable {G G' : Type*} [Group G] [Group G']

/-- The factor `(f g)⁻¹` by which a point of a torsor induced along `f` changes when its argument
is moved by `g`. -/
def inducedTwist (f : G →* G') (g : G) : G' :=
  (f g)⁻¹

/-- The factor reverses products. -/
theorem inducedTwist_mul (f : G →* G') (g h : G) :
    inducedTwist f (g * h) = inducedTwist f h * inducedTwist f g := by
  simp [inducedTwist]

/-- The torsor `G' ×^G P` induced from a `G`-torsor `P` along `f : G →* G'`, realised as the
maps `ψ : P → G'` with `ψ (g • p) = ψ p * (f g)⁻¹`; `G'` acts by left multiplication of values.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
@[ext]
structure Induced (f : G →* G') (P : Type*) [Torsor G P] where
  /-- The underlying map `P → G'`. -/
  toFun : P → G'
  /-- Equivariance for the right action of `G` on `G'` through `f`. -/
  toFun_smul : ∀ (g : G) (p : P), toFun (g • p) = toFun p * inducedTwist f g

namespace Induced

variable {f : G →* G'} {P : Type*} [Torsor G P]

/-- The image `[1, p]` of `p ∈ P` in the induced torsor: the map `q ↦ f (q /ₛ p)⁻¹`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def of (p : P) : Induced f P :=
  ⟨fun q => inducedTwist f (q /ₛ p), fun g q => by rw [smul_sdiv_assoc, inducedTwist_mul]⟩

variable (f P) in
/-- The induced torsor is a `G'`-torsor; `ψ₁ /ₛ ψ₂` is `ψ₁ p * (ψ₂ p)⁻¹` at a chosen `p ∈ P`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
instance instTorsor : Torsor G' (Induced f P) where
  smul g' ψ := ⟨fun p => g' * ψ.toFun p, fun g p => by rw [ψ.toFun_smul, mul_assoc]⟩
  one_smul ψ := Induced.ext (funext fun _ => one_mul _)
  mul_smul a b ψ := Induced.ext (funext fun _ => mul_assoc a b _)
  sdiv ψ₁ ψ₂ := ψ₁.toFun (Classical.arbitrary P) * (ψ₂.toFun (Classical.arbitrary P))⁻¹
  nonempty := ⟨of (Classical.arbitrary P)⟩
  sdiv_smul' ψ₁ ψ₂ := Induced.ext (funext fun p => by
    obtain ⟨g, rfl⟩ : ∃ g : G, g • Classical.arbitrary P = p :=
      ⟨_, sdiv_smul p (Classical.arbitrary P)⟩
    change _ * _ * ψ₂.toFun _ = ψ₁.toFun _
    rw [ψ₁.toFun_smul, ψ₂.toFun_smul, mul_assoc, inv_mul_cancel_left])
  smul_sdiv' g ψ := mul_inv_cancel_right g _

/-- The map of induced torsors `G' ×^G P → K' ×^K Q` given by `ι' : G' → K'` and a map
`m : P → Q` (equivariant along some `ι : G → K` with `ι' ∘ f = f' ∘ ι`): `[g', p] ↦ [ι' g', m p]`,
evaluated at a chosen `p ∈ P`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def map {K K' : Type*} [Group K] [Group K'] {f' : K →* K'} {Q : Type*} [Torsor K Q]
    (ι' : G' →* K') (m : P → Q) (ψ : Induced f P) : Induced f' Q :=
  ⟨fun q => ι' (ψ.toFun (Classical.arbitrary P)) * inducedTwist f' (q /ₛ m (Classical.arbitrary P)),
    fun g q => by rw [smul_sdiv_assoc, inducedTwist_mul, mul_assoc]⟩

end Induced

end Induced

variable {k H} {R : Type u₃} [CommRing R] [Algebra k R] {R' : Type u₄} [CommRing R'] [Algebra k R']

/-- The base change `E_{R'}` of a torsor on `D_R` along a `k`-algebra map `R → R'`: the torsors
induced along `G(O_R) → G(O_{R'})` and `G(F_R) → G(F_{R'})`, with the induced restriction.
NARROWER THAN THE PRINT, by inheritance from `DiscTorsor`: only trivial torsors are carried, while
the print (Remark 2.1.3, p. 23; p. 24) allows any ⸤G-torsors over D_K⸥ or ⸤G-torsors over D_R⸥.
On that carrier `baseChange` is total: it is defined for every `E` and every `φ`.
Torsors trivial over `D_R` only: a torsor trivial only locally on `Spec R` is not a `DiscTorsor`,
and its base change is not defined here. The map `p ↦ Induced.of p` from the trivialisations of `E`
to those of `E_{R'}` is equivariant along `ArcGroup.map φ` and commutes with restriction, so the
restriction does not depend on the point chosen inside `Induced.map`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def baseChange (φ : R →ₐ[k] R') (E : DiscTorsor.{v} k H R) :
    DiscTorsor.{max v u₂ u₄} k H R' where
  Triv := Induced (ArcGroup.map k H φ) E.Triv
  GenTriv := Induced (LoopGroup.map k H φ) E.GenTriv
  restrict := Induced.map (ArcGroup.toLoopGroup k H R') E.restrict
  restrict_smul g ψ := Induced.ext (funext fun _ => by
    change _ * _ = _ * (_ * _)
    exact (congrArg (· * _) (map_mul (ArcGroup.toLoopGroup k H R') g _)).trans (mul_assoc _ _ _))

/-- The base change `β_{R'} : E₁|_{D*_{R'}} ≅ E₂|_{D*_{R'}}` of `β` along `R → R'`, as a map of
generic trivialisations of the base-changed torsors, for torsors trivial over `D_R` only.
NARROWER THAN THE PRINT, by inheritance from `DiscTorsor`: `E₁` and `E₂` are trivial torsors, while
the print (Remark 2.1.3, p. 23; p. 24) allows any ⸤G-torsors over D_K⸥ or ⸤G-torsors over D_R⸥.
On that carrier `baseChangeHom` is total: it is defined for every `β` and every `φ`.
The printed `β : E₁|_{D*} ≅ E₂|_{D*}` is recorded contravariantly, as its pullback
`E₂.GenTriv → E₁.GenTriv`, `φ₂ ↦ φ₂ ∘ β`; on the points `[1, p]` it is `[1, p] ↦ [1, β p]`, so the
value does not depend on the point chosen inside `Induced.map`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def baseChangeHom (φ : R →ₐ[k] R') {E₁ E₂ : DiscTorsor.{v} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) :
    (E₂.baseChange φ).GenTriv →[LoopGroup k H R'] (E₁.baseChange φ).GenTriv where
  toFun := Induced.map (MonoidHom.id _) β
  map_smul' g _ := Induced.ext (funext fun _ => mul_assoc g _ _)

/-- The relative position `Inv(β) ∈ G(O)\G(F)/G(O)` of an isomorphism
`β : E₁|_{D*} ≅ E₂|_{D*}`, given by its pullback `φ₂ ↦ φ₂ ∘ β` on generic trivialisations: the
double coset of `g = β (φ₂|_{D*}) /ₛ φ₁|_{D*} ∈ G(F)`, i.e. `φ₂ ∘ β = g ∘ φ₁`, `g = φ₂ β φ₁⁻¹`,
for chosen trivialisations `φ₁, φ₂` over `D`. Over an algebraically closed field `R` this is the
source's `Inv(β)`; over any other `R` it is the `R`-double coset, a finer invariant than the
source's (see `relativePositionAlgClosure`, `relativePositionAt`). Torsors trivial over `D_R`
only. Direction: for `E₁ = E₂ = E⁰` and `β` the pullback `φ ↦ φ · c` along `c ∈ G(F)` the value
is `mk c`: the representative is `c`, not `c⁻¹` (the two classes may coincide, e.g. `c ∈ G(O)`;
they differ on `𝔾_m` at `c = t`); the inverse of `β` has the class of `g⁻¹`. Not claimed: the
identification with `X_•(T)^+` (Cartan decomposition, for `k` algebraically closed and `G`
reductive), which is the source's regime and is not assumed here.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def relativePosition {E₁ E₂ : DiscTorsor.{v} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) :
    DoubleCoset.Quotient ((ArcGroup.toLoopGroup k H R).range : Set (LoopGroup k H R))
      (ArcGroup.toLoopGroup k H R).range :=
  DoubleCoset.mk _ _
    (β (E₂.restrict (Classical.arbitrary E₂.Triv)) /ₛ E₁.restrict (Classical.arbitrary E₁.Triv))

/-- The relative position over a field `K` that need not be algebraically closed (Remark 2.1.3):
`Inv(β) := Inv(β_{K̄})`, in the double cosets over the algebraic closure `K̄ = AlgebraicClosure K`.
For torsors trivial over `D_K` only: the source's torsors need only become trivial over `D_{K̄}`.
Its value is the class of the image in `G(K̄((t)))` of the `g = φ₂ β φ₁⁻¹` of `relativePosition`,
not of its inverse. Not claimed: independence of the choice of `K̄`, and the identification of
these double cosets with `G(O)\G(F)/G(O) ≅ X_•(T)^+`.
See more: zhu-intro-affine-grassmannians, Remark 2.1.3.
Catalogue: rt-def-relative-position-two-torsors. -/
def relativePositionAlgClosure {K : Type u₃} [Field K] [Algebra k K]
    {E₁ E₂ : DiscTorsor.{v} k H K} (β : E₂.GenTriv →[LoopGroup k H K] E₁.GenTriv) :
    DoubleCoset.Quotient
      ((ArcGroup.toLoopGroup k H (AlgebraicClosure K)).range :
        Set (LoopGroup k H (AlgebraicClosure K)))
      (ArcGroup.toLoopGroup k H (AlgebraicClosure K)).range :=
  relativePosition (baseChangeHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) β)

/-- The relative position `Inv_x(β)` at the point `x` of `Spec R`: that of the isomorphism induced by
`β` over the algebraic closure of the residue field of `x`, as a double coset.  It is the class of the
image of `g = φ₂ β φ₁⁻¹`, not of its inverse, as for `relativePosition`.

How it differs from the source: `E₁` and `E₂` are trivial torsors, given as a `DiscTorsor`, while the source
takes any two `G`-torsors over `D_R`; these need only become trivial over the disc of the algebraic
closure.  The double cosets are not identified with dominant coweights either (this needs the Cartan
decomposition), so that values at different points are not compared and `Inv_x(β) ≤ μ` is not stated.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-relative-position-two-torsors. -/
def relativePositionAt {E₁ E₂ : DiscTorsor.{v} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (x : PrimeSpectrum R) :
    DoubleCoset.Quotient
      ((ArcGroup.toLoopGroup k H (AlgebraicClosure x.asIdeal.ResidueField)).range :
        Set (LoopGroup k H (AlgebraicClosure x.asIdeal.ResidueField)))
      (ArcGroup.toLoopGroup k H (AlgebraicClosure x.asIdeal.ResidueField)).range :=
  relativePositionAlgClosure (baseChangeHom (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField) β)

end DiscTorsor

/-- The negative loop group `L⁻G(R) = G(R[t⁻¹])`, with `t⁻¹` the variable of the polynomial
ring `R[s]`.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
abbrev NegativeLoopGroup (R : Type*) [CommRing R] [Algebra k R] := Points k H (Polynomial R)

/-- The inclusion `L⁻G(k) = G(k[t⁻¹]) → G(k((t)))`, induced by `k[s] → k((t))`, `s ↦ t⁻¹`.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def NegativeLoopGroup.toLoopGroup : NegativeLoopGroup k H k →* LoopGroup k H k :=
  pointsMap k H (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k))

/-- The inclusion `L⁻G(R) = G(R[t⁻¹]) → G(R((t)))` at a `k`-algebra `R`, induced by the
`k`-algebra map `R[s] → R((t))`, `s ↦ t⁻¹`; at `R = k` it is `NegativeLoopGroup.toLoopGroup`.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def NegativeLoopGroup.toLoopGroupOver (R : Type*) [CommRing R] [Algebra k R] :
    Points k H (Polynomial R) →* LoopGroup k H R :=
  pointsMap k H
    { (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : R) : LaurentSeries R)).toRingHom with
      commutes' := fun r => by
        change Polynomial.aeval _ (Polynomial.C (algebraMap k R r)) = _
        rw [Polynomial.aeval_C, HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
          PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply] }

namespace AffineGrassmannian

/-- The opposite Schubert cell `Gr^λ = L⁻G · t^λ ⊆ Gr_G(k)` on `k`-points: the orbit of the
point `t^λ G(O)` under `L⁻G(k) = G(k[t⁻¹])`, for a cocharacter `λ`. Auxiliary: the special case
`R = k` of `oppositeSchubertCellOver`.
Regime: the source works under standing assumptions on `k` and `G` (p. 23); here `k` is any
commutative ring and `G = Spec H` for any commutative Hopf `k`-algebra `H`, not asked reductive;
recovered by taking `k` an algebraically closed field and `H` the Hopf algebra of a reductive
group over `k`.
Not claimed: the structure of a locally closed sub-ind-scheme of `Gr` on the cell (Prop. 2.3.3
(1), p. 31 of the source); `oppositeSchubertCell` is a set of `k`-points and carries no
ind-scheme structure.
See more: zhu-intro-affine-grassmannians, §2.3, prose (auxiliary; the form at every `R` is
`oppositeSchubertCellOver`).
Catalogue: rt-def-opposite-schubert-cell. -/
def oppositeSchubertCell (lam : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  Set.range fun g : NegativeLoopGroup k H k =>
    (QuotientGroup.mk (NegativeLoopGroup.toLoopGroup k H g * tPow k H lam) :
      AffineGrassmannian k H k)

/-- The opposite Schubert cell `Gr^λ = L⁻G · t^λ ⊆ Gr` on `R`-points, for every `k`-algebra `R`:
the orbit of `t^λ G(R[[t]])` under the presheaf of groups `L⁻G(R) = G(R[t⁻¹])` acting on
`Gr(R) = G(R((t)))/G(R[[t]])`, with `t^λ` mapped to `G(R((t)))` along `k → R`. Here `Gr` is the
quotient prestack: at every `R` the type `AffineGrassmannian k H R` is the coset space of groups
of points, not sheafified, while the source describes the points of `Gr` differently, as pairs
(p. 24); the two are not claimed to agree at a general ring `R`. The orbit is taken at each `R`
(the image presheaf of `g ↦ g · t^λ`). It can be smaller than the printed `Gr^λ(R)` (`GL₂`,
`λ = (1,0)`, a non-free summand of `R²`; argued, not formalised). Not claimed: its
sheafification, and that it is a locally closed sub-ind-scheme (Prop. 2.3.3 (1)).
Regime: the source works under standing assumptions on `k` and `G` (p. 23); here `k` is any
commutative ring and `G = Spec H` for any commutative Hopf `k`-algebra `H`, not asked reductive;
recovered by taking `k` an algebraically closed field and `H` the Hopf algebra of a reductive
group over `k`; the comparison with the printed `Gr^λ(R)` at a general `R` is as said above.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-cell. -/
def oppositeSchubertCellOver (R : Type*) [CommRing R] [Algebra k R]
    (lam : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H R) :=
  Set.range fun g : Points k H (Polynomial R) =>
    (QuotientGroup.mk (NegativeLoopGroup.toLoopGroupOver k H R g *
      LoopGroup.map k H (Algebra.ofId k R) (tPow k H lam)) : AffineGrassmannian k H R)

end AffineGrassmannian

end AlgebraicGeometry
