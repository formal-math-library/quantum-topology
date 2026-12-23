import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Topology.Stratified.Whitney
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.WithBotTop

universe w u v

open CategoryTheory Limits Set

noncomputable section

set_option hygiene false in
local notation "𝔇[" Y "]" => DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) Y)

namespace Stratification

variable {ι : Type v}

/-- The dual perversity `p*(S) = -p(S) - dim S` of `p : ι → ℤ`, `dim S` the real dimension of `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.16, unnumbered, prose.
Catalogue: rt-def-dual-perversity. -/
def dualPerversity (dim : ι → ℕ) (p : ι → ℤ) : ι → ℤ := fun S => -p S - dim S

/-- The middle (autodual) perversity `p^{1/2}(S) = -dim S / 2`, defined when every stratum has
even (real) dimension.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.16, unnumbered, prose.
Catalogue: rt-def-middle-perversity. -/
def middlePerversity (dim : ι → ℕ) (_h : ∀ S, Even (dim S)) : ι → ℤ :=
  fun S => -((dim S : ℤ) / 2)

/-- Condition (2.1.10.1): `p(S) ≥ p(T)` whenever the stratum `S` lies in the closure of `T`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.1.10, unnumbered, prose,
condition (2.1.10.1).
Catalogue: rt-def-monotone-perversity. -/
def IsMonotonePerversity {X : Type u} [TopologicalSpace X] (𝒮 : Stratification X ι)
    (p : ι → ℤ) : Prop :=
  ∀ α β, 𝒮.strat ⁻¹' {α} ⊆ closure (𝒮.strat ⁻¹' {β}) → p β ≤ p α

/-- A dimension perversity (BBD 2.2.1): a function `p` on the even integers `n ≥ 0` such that
`p` and `p*(n) = -n - p(n)` both decrease, i.e. `0 ≤ p(n) - p(m) ≤ m - n` for `n < m`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.1, unnumbered, prose.
Catalogue: rt-def-dimension-dependent-perversity-complex-algebraic-varieties. -/
structure DimensionPerversity where
  /-- The value `p(n)` at an even `n ≥ 0`. -/
  toFun : {n : ℕ // Even n} → ℤ
  /-- `0 ≤ p(n) - p(m) ≤ m - n` for `n < m`. -/
  le_sub : ∀ n m : {n : ℕ // Even n}, n.1 < m.1 →
    0 ≤ toFun n - toFun m ∧ toFun n - toFun m ≤ (m.1 : ℤ) - n.1

namespace DimensionPerversity

/-- The dual dimension perversity `p*(n) = -n - p(n)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.1, unnumbered, prose.
Catalogue: rt-def-dimension-dependent-perversity-complex-algebraic-varieties. -/
def dual (P : DimensionPerversity) : DimensionPerversity where
  toFun n := -(n.1 : ℤ) - P.toFun n
  le_sub n m h := by have := P.le_sub n m h; constructor <;> omega

/-- The perversity `p_𝒮(S) = p(2 dim_alg S) = p(dim_top S)` induced on strata of algebraic
dimensions `dimAlg`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.1, unnumbered, prose.
Catalogue: rt-def-dimension-dependent-perversity-complex-algebraic-varieties. -/
def toPerversity (P : DimensionPerversity) (dimAlg : ι → ℕ) : ι → ℤ :=
  fun S => P.toFun ⟨2 * dimAlg S, even_two_mul _⟩

end DimensionPerversity

end Stratification

namespace TopCat.Sheaf

variable {Y : TopCat.{u}} (R : Type u) [CommRing R]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- `n₊D^{≤k}` (BBD 3.3.2 shifted by `k`): `Hⁱ K = 0` for `i > k + 1` and every stalk of
`H^{k+1} K` is torsion.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.3.4.
Catalogue: rt-def-perversity-t-structure-integer-coefficients-glued-n-n. -/
def torsionPlusLE (k : ℤ) : ObjectProperty 𝔇[Y] :=
  fun K => DerivedCategory.TStructure.t.le (k + 1) K ∧ ∀ y : Y,
    Module.IsTorsion R (((DerivedCategory.homologyFunctor _ (k + 1)).obj K).presheaf.stalk y)

/-- `n₊D^{≥k}` (BBD 3.3.2 shifted by `k`): `Hⁱ K = 0` for `i < k` and every stalk of `H^k K` is
torsion-free.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.3.4.
Catalogue: rt-def-perversity-t-structure-integer-coefficients-glued-n-n. -/
def torsionPlusGE (k : ℤ) : ObjectProperty 𝔇[Y] :=
  fun K => DerivedCategory.TStructure.t.ge k K ∧ ∀ y : Y,
    Module.IsTorsionFree R (((DerivedCategory.homologyFunctor _ k).obj K).presheaf.stalk y)

end TopCat.Sheaf

namespace TopCat.Stratification

variable {X : TopCat.{u}} (𝒮 : X.Stratification) (R : Type u) [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]

/-- The functors `i_S^*`, `i_{S!}`, `i_S^!` of the strata `S` of `𝒮` on `D(X, R)`: `i_S^*`
restricts cohomology sheaves, `i_{S!} ⊣ i_S^!`, `i_S^* i_{S!} ≅ 𝟭`, `i_T^* i_{S!} = 0` (`T ≠ S`),
and every `K` with `i_T^*K = 0` for all `T ≠ S` is `i_{S!}G` for some `G` (the complexes
supported on `S` are `i_{S!}D(S)`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 2.1.2.
Catalogue: rt-def-perverse-t-structure-support-conditions. -/
structure StrataFunctors where
  /-- `i_S^* : D(X) ⥤ D(S)`. -/
  iUpperStar (i : 𝒮.ι) : 𝔇[X] ⥤ 𝔇[TopCat.of (𝒮.stratum i)]
  /-- `Hⁿ(i_S^*K) ≅ (HⁿK)|_S`. -/
  homologyIso (i : 𝒮.ι) (n : ℤ) (K : 𝔇[X]) :
    (DerivedCategory.homologyFunctor _ n).obj ((iUpperStar i).obj K) ≅
      ((DerivedCategory.homologyFunctor _ n).obj K).restrictSubset (𝒮.stratum i)
  /-- `i_{S!} : D(S) ⥤ D(X)`. -/
  iLowerShriek (i : 𝒮.ι) : 𝔇[TopCat.of (𝒮.stratum i)] ⥤ 𝔇[X]
  /-- `i_S^! : D(X) ⥤ D(S)`. -/
  iUpperShriek (i : 𝒮.ι) : 𝔇[X] ⥤ 𝔇[TopCat.of (𝒮.stratum i)]
  /-- `i_{S!} ⊣ i_S^!`. -/
  adjShriek (i : 𝒮.ι) : iLowerShriek i ⊣ iUpperShriek i
  /-- `i_S^* i_{S!} ≅ 𝟭`. -/
  iLowerShriekCompIso (i : 𝒮.ι) : iLowerShriek i ⋙ iUpperStar i ≅ 𝟭 _
  /-- `i_T^* i_{S!} = 0` for `T ≠ S`. -/
  isZero_iUpperStar_iLowerShriek {i j : 𝒮.ι} (h : i ≠ j) (G) :
    IsZero ((iUpperStar j).obj ((iLowerShriek i).obj G))
  /-- `K ≅ i_{S!}G` for some `G` when `i_T^*K = 0` for every `T ≠ S`. -/
  exists_iLowerShriek_iso (i : 𝒮.ι) (K : 𝔇[X])
    (hK : ∀ j, j ≠ i → IsZero ((iUpperStar j).obj K)) :
    ∃ G, Nonempty ((iLowerShriek i).obj G ≅ K)

namespace StrataFunctors

variable {𝒮 R} (F : 𝒮.StrataFunctors R)

/-- `ᵖD^{≤0}`: the `K` with `Hⁿ(i_S^*K) = 0` for `n > p(S)`, for every stratum `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 2.1.2.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.19.
Catalogue: rt-def-perverse-t-structure-support-conditions. -/
def perverseLE (p : 𝒮.ι → ℤ) : ObjectProperty 𝔇[X] :=
  fun K => ∀ i, DerivedCategory.TStructure.t.le (p i) ((F.iUpperStar i).obj K)

/-- `ᵖD^{≥0}`: the `K` in `D⁺` with `Hⁿ(i_S^!K) = 0` for `n < p(S)`, for every stratum `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 2.1.2.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.19.
Catalogue: rt-def-perverse-t-structure-support-conditions. -/
def perverseGE (p : 𝒮.ι → ℤ) : ObjectProperty 𝔇[X] :=
  fun K => (∃ n : ℤ, DerivedCategory.TStructure.t.ge n K) ∧
    ∀ i, DerivedCategory.TStructure.t.ge (p i) ((F.iUpperShriek i).obj K)

/-- The co-support condition for strata of complex dimensions `dimC`: `ᵖD^{≥0}` for the middle
perversity of the real dimensions `2 dimC`, i.e. `Hⁿ(i_S^!K) = 0` for `n < -dim_ℂ S`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2.3, unnumbered.
Catalogue: rt-def-co-support-condition. -/
def IsCoSupport (dimC : 𝒮.ι → ℕ) : ObjectProperty 𝔇[X] :=
  F.perverseGE (_root_.Stratification.middlePerversity (fun i => 2 * dimC i)
    fun _ => even_two_mul _)

/-- Artin's invariant `d(K) ∈ [-∞, +∞]`: the least `d` with `K ∈ ᵖD^{≤d} = ᵖ⁺ᵈD^{≤0}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.1.1, unnumbered (in the proof of
Théorème 4.1.1).
Catalogue: rt-con-artin-s-invariant-d-d-least-perversity-bound-containing-cons. -/
def artinInvariant (p : 𝒮.ι → ℤ) (K : 𝔇[X]) : EInt :=
  ⨅ (n : ℤ) (_ : F.perverseLE (fun i => p i + n) K), (n : EInt)

end StrataFunctors

end TopCat.Stratification

namespace TopCat.Stratification.StrataFunctors

variable {X : TopCat.{u}} {𝒮 : X.Stratification} {R : Type u} [CommRing R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]
  (F : 𝒮.StrataFunctors R)

/-- `ᵖ⁺D^{≤0}` (BBD 3.3.4): `i_S^*K ∈ n₊D^{≤p(S)}` for every stratum `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.3.4.
Catalogue: rt-def-perversity-t-structure-integer-coefficients-glued-n-n. -/
def perverseLEPlus (p : 𝒮.ι → ℤ) : ObjectProperty 𝔇[X] :=
  fun K => ∀ i, Sheaf.torsionPlusLE R (p i) ((F.iUpperStar i).obj K)

/-- `ᵖ⁺D^{≥0}` (BBD 3.3.4): `K ∈ D⁺` and `i_S^!K ∈ n₊D^{≥p(S)}` for every stratum `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.3.4.
Catalogue: rt-def-perversity-t-structure-integer-coefficients-glued-n-n. -/
def perverseGEPlus (p : 𝒮.ι → ℤ) : ObjectProperty 𝔇[X] :=
  fun K => (∃ n : ℤ, DerivedCategory.TStructure.t.ge n K) ∧
    ∀ i, Sheaf.torsionPlusGE R (p i) ((F.iUpperShriek i).obj K)

end TopCat.Stratification.StrataFunctors
