/-
The cosets of the loop group of a split torus by its arc group, at reduced rings.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.RingTheory.LaurentSeries.Derivation
import Canon.Lemmas.RingTheory.LaurentSeries.UnitsReduced
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Loops in a split torus

For the torus `T = Spec k[X]` the points of `T` with values in `R` are the homomorphisms
`X → Rˣ`.  Composing with the degree of units of `R((t))` labels a loop by a family, additive
in the character, of locally constant functions on `Spec R`; for `X` free and `R` reduced this
identifies `LT(R)/L⁺T(R)` with the locally constant functions on `Spec R` with values in the
cocharacters.  This is the description of the reduced affine Grassmannian of a torus as a discrete
set, at the level of cosets.

## Main definitions

* `HopfAlgebra.charactersEval`: a point of `Spec k[X]` as a homomorphism on characters.
* `AlgebraicGeometry.torusLoopDegree`: the degree of a loop in the torus.
* `LocallyConstant.addHomEquiv`: additive families of locally constant functions.
* `AlgebraicGeometry.torusCosetEquiv`: the cosets as locally constant cocharacters.
-/

noncomputable section

open WithConv

namespace HopfAlgebra

variable (k : Type*) [CommRing k] (X : Type*) [AddCommGroup X] (R : Type*) [CommRing R]
  [Algebra k R]

/-- A point of the torus `Spec k[X]` with values in `R`, evaluated on the characters. -/
def charactersEval :
    Points k (AddMonoidAlgebra k X) R →* (Multiplicative X →* Rˣ) where
  toFun g :=
    MonoidHom.toHomUnits
      (((g.val.ofConv : AddMonoidAlgebra k X →ₐ[k] R) : AddMonoidAlgebra k X →* R).comp
        (AddMonoidAlgebra.of k X))
  map_one' := MonoidHom.ext fun x => Units.ext <| by simp [AlgHom.convOne_apply]
  map_mul' g h := MonoidHom.ext fun x => Units.ext <| by simp [AlgHom.convMul_apply]

/-- The value of a point at a character is the value of its algebra map. -/
theorem coe_charactersEval (g : Points k (AddMonoidAlgebra k X) R) (x : Multiplicative X) :
    (charactersEval k X R g x : R) = g.val.ofConv (AddMonoidAlgebra.single x.toAdd 1) :=
  rfl

/-- The points of `Spec k[X]` with values in `R` are the homomorphisms `X → Rˣ`. -/
theorem charactersEval_bijective : Function.Bijective (charactersEval k X R) := by
  constructor
  · intro g h hgh
    refine Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext' ?_ (by ext)))
    exact MonoidHom.ext fun x => congrArg Units.val (DFunLike.congr_fun hgh x)
  · intro t
    refine ⟨Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R X ((Units.coeHom R).comp t)),
      MonoidHom.ext fun x => Units.ext ?_⟩
    rw [coe_charactersEval]
    change AddMonoidAlgebra.lift k R X ((Units.coeHom R).comp t)
      (AddMonoidAlgebra.single x.toAdd 1) = _
    simp

variable {R}

/-- The evaluation on characters commutes with maps of algebras. -/
theorem charactersEval_pointsMap {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k (AddMonoidAlgebra k X) R) :
    charactersEval k X S (pointsMap k _ φ g) =
      (Units.map (φ : R →* S)).comp (charactersEval k X R g) :=
  MonoidHom.ext fun _ => Units.ext rfl

end HopfAlgebra

namespace LocallyConstant

variable (S : Type*) [TopologicalSpace S] (X : Type*) [AddCommGroup X] [Module.Finite ℤ X]

/-- For finitely generated `X` an additive family, indexed by `X`, of locally constant integer
functions is a locally constant function with values in the additive maps `X → ℤ`. -/
def addHomEquiv : (X →+ LocallyConstant S ℤ) ≃+ LocallyConstant S (X →+ ℤ) where
  toFun F := ⟨fun p => (LocallyConstant.evalAddMonoidHom p).comp F, by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h : ∀ x ∈ s, ∀ᶠ q in nhds p, F x q = F x p := fun x _ =>
      (IsLocallyConstant.iff_eventually_eq _).1 (F x).isLocallyConstant p
    filter_upwards [(Filter.eventually_all_finset s).2 h] with q hq
    refine AddMonoidHom.toIntLinearMap_injective (LinearMap.ext_on hs fun x hx => ?_)
    exact hq x hx⟩
  invFun G :=
    { toFun := fun x => G.map (fun φ => φ x)
      map_zero' := LocallyConstant.ext fun p => map_zero (G p)
      map_add' := fun x y => LocallyConstant.ext fun p => map_add (G p) x y }
  left_inv F := AddMonoidHom.ext fun x => LocallyConstant.ext fun p => rfl
  right_inv G := LocallyConstant.ext fun p => AddMonoidHom.ext fun x => rfl
  map_add' F F' := LocallyConstant.ext fun p => AddMonoidHom.ext fun x => rfl

@[simp]
theorem addHomEquiv_apply (F : X →+ LocallyConstant S ℤ) (p : S) (x : X) :
    addHomEquiv S X F p x = F x p :=
  rfl

end LocallyConstant

namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type*) [CommRing k] (X : Type*) [AddCommGroup X] (R : Type*) [CommRing R]
  [Algebra k R]

/-- The degree of a loop in the torus `Spec k[X]`: an additive family, indexed by the characters,
of locally constant functions on `Spec R`. -/
def torusLoopDegree :
    LoopGroup k (AddMonoidAlgebra k X) R →*
      Multiplicative (X →+ LocallyConstant (PrimeSpectrum R) ℤ) where
  toFun g := Multiplicative.ofAdd
    (MonoidHom.toAdditiveLeft ((LaurentSeries.unitsDegree R).comp (charactersEval k X _ g)))
  map_one' := Multiplicative.toAdd.injective <| AddMonoidHom.ext fun x =>
    LocallyConstant.ext fun p => by
      rw [map_one]
      exact LaurentSeries.degreeAt_one p
  map_mul' g h := Multiplicative.toAdd.injective <| AddMonoidHom.ext fun x =>
    LocallyConstant.ext fun p => by
      rw [map_mul]
      exact LaurentSeries.degreeAt_mul _ _ p

@[simp]
theorem torusLoopDegree_apply (g : LoopGroup k (AddMonoidAlgebra k X) R) (x : X)
    (p : PrimeSpectrum R) :
    Multiplicative.toAdd (torusLoopDegree k X R g) x p =
      LaurentSeries.degreeAt
        (charactersEval k X (LaurentSeries R) g (Multiplicative.ofAdd x) : LaurentSeries R) p :=
  rfl

/-- For free `X` every family of locally constant functions is the degree of a loop. -/
theorem torusLoopDegree_surjective [Module.Free ℤ X] :
    Function.Surjective (torusLoopDegree k X R) := by
  intro d'
  obtain ⟨d, rfl⟩ := Multiplicative.ofAdd.surjective d'
  let b := Module.Free.chooseBasis ℤ X
  choose u hu using fun i => LaurentSeries.unitsDegree_surjective R (Multiplicative.ofAdd (d (b i)))
  let L : X →ₗ[ℤ] Additive (LaurentSeries R)ˣ := b.constr ℤ fun i => Additive.ofMul (u i)
  obtain ⟨g, hg⟩ := (charactersEval_bijective k X (LaurentSeries R)).2
    (AddMonoidHom.toMultiplicativeLeft L.toAddMonoidHom)
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  refine AddMonoidHom.toIntLinearMap_injective (b.ext fun i => ?_)
  refine LocallyConstant.ext fun p => ?_
  change Multiplicative.toAdd (torusLoopDegree k X R g) (b i) p = d (b i) p
  rw [torusLoopDegree_apply, hg, ← LaurentSeries.unitsDegree_apply]
  have hL : L (b i) = Additive.ofMul (u i) := b.constr_basis ℤ _ i
  change Multiplicative.toAdd (LaurentSeries.unitsDegree R (Additive.toMul (L (b i)))) p = _
  rw [hL, toMul_ofMul, hu]
  rfl

/-- Over a reduced ring the loops of degree zero are the arcs. -/
theorem ker_torusLoopDegree [IsReduced R] :
    (torusLoopDegree k X R).ker = (ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R).range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hmem : ∀ x : Multiplicative X, charactersEval k X (LaurentSeries R) g x ∈
        (Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* LaurentSeries R)).range := by
      intro x
      rw [← LaurentSeries.ker_unitsDegree, MonoidHom.mem_ker]
      exact Multiplicative.toAdd.injective
        (DFunLike.congr_fun (congrArg Multiplicative.toAdd hg) x.toAdd)
    choose q hq using hmem
    have hinj : Function.Injective
        (Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* LaurentSeries R)) :=
      Units.map_injective HahnSeries.ofPowerSeries_injective
    let s : Multiplicative X →* (PowerSeries R)ˣ := MonoidHom.mk' q fun x y => hinj <| by
      rw [map_mul, hq, hq, hq, map_mul]
    obtain ⟨a, ha⟩ := (charactersEval_bijective k X (PowerSeries R)).2 s
    refine ⟨a, (charactersEval_bijective k X (LaurentSeries R)).1 (MonoidHom.ext fun x => ?_)⟩
    rw [ArcGroup.toLoopGroup, charactersEval_pointsMap, ha]
    exact hq x
  · rintro ⟨a, rfl⟩
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun x => LocallyConstant.ext fun p => ?_)
    rw [torusLoopDegree_apply, ArcGroup.toLoopGroup, charactersEval_pointsMap]
    exact LaurentSeries.degreeAt_ofPowerSeries _ p

/-- The cosets of the loops in a split torus by the arcs, over a reduced ring, are the locally
constant functions on the spectrum with values in the cocharacters. -/
def torusCosetEquiv [IsReduced R] [Module.Free ℤ X] [Module.Finite ℤ X] :
    AffineGrassmannian k (AddMonoidAlgebra k X) R ≃
      LocallyConstant (PrimeSpectrum R) (X →+ ℤ) :=
  ((Subgroup.quotientEquivOfEq (ker_torusLoopDegree k X R)).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (torusLoopDegree_surjective k X R)).toEquiv).trans
    (Multiplicative.toAdd.trans (LocallyConstant.addHomEquiv (PrimeSpectrum R) X).toEquiv)

/-- The cocharacter of the coset of a loop, at a prime and a character. -/
theorem torusCosetEquiv_ofLoop [IsReduced R] [Module.Free ℤ X] [Module.Finite ℤ X]
    (g : LoopGroup k (AddMonoidAlgebra k X) R) (p : PrimeSpectrum R) (x : X) :
    torusCosetEquiv k X R (AffineGrassmannian.ofLoop k _ R g) p x =
      LaurentSeries.degreeAt
        (charactersEval k X (LaurentSeries R) g (Multiplicative.ofAdd x) : LaurentSeries R) p :=
  rfl

variable {R}

/-- The cocharacter of the coset of a product of loops is the sum. -/
theorem torusCosetEquiv_mul [IsReduced R] [Module.Free ℤ X] [Module.Finite ℤ X]
    (g g' : LoopGroup k (AddMonoidAlgebra k X) R) :
    torusCosetEquiv k X R (AffineGrassmannian.ofLoop k _ R (g * g')) =
      torusCosetEquiv k X R (AffineGrassmannian.ofLoop k _ R g) +
        torusCosetEquiv k X R (AffineGrassmannian.ofLoop k _ R g') :=
  LocallyConstant.ext fun p => AddMonoidHom.ext fun x => by
    simp only [LocallyConstant.coe_add, Pi.add_apply, AddMonoidHom.add_apply,
      torusCosetEquiv_ofLoop, map_mul, MonoidHom.mul_apply, LaurentSeries.degreeAt_mul]

/-- The degree of a loop commutes with a change of coefficients. -/
theorem torusLoopDegree_map {R' : Type*} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (g : LoopGroup k (AddMonoidAlgebra k X) R) (x : X) (q : PrimeSpectrum R') :
    Multiplicative.toAdd (torusLoopDegree k X R'
        (pointsMap k _ (LaurentSeries.mapCoeffAlgHom φ) g)) x q =
      Multiplicative.toAdd (torusLoopDegree k X R g) x (PrimeSpectrum.comap φ.toRingHom q) := by
  rw [torusLoopDegree_apply, torusLoopDegree_apply, charactersEval_pointsMap]
  exact LaurentSeries.degreeAt_map φ.toRingHom _ q

end AlgebraicGeometry
