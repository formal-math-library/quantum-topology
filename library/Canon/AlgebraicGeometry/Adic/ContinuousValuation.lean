import Canon.Topology.Algebra.HuberRing
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Order.GroupWithZero.Lex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Algebra.Category.Ring.Basic

open scoped NNReal

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

def Valuation.IsContinuous {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) : Prop :=
  ∀ b : A, IsOpen {a : A | v a < v b}

def ValuativeRel.IsContinuous (v : ValuativeRel A) : Prop :=
  ∀ b : A, IsOpen {a : A | ¬ v.vle b a}

namespace AlgebraicGeometry

variable (A) in
def Cont : Type u :=
  {v : ValuativeRel A // v.IsContinuous}

instance : TopologicalSpace (Cont A) :=
  .generateFrom (Set.range fun p : A × A => {x : Cont A | x.1.vle p.1 p.2 ∧ ¬ x.1.vle p.2 0})

end AlgebraicGeometry

def Spa (P : HuberPair A) : Type u :=
  {v : ValuativeRel A // v.IsContinuous ∧ ∀ a ∈ P.plus, v.vle a 1}

instance (P : HuberPair A) : TopologicalSpace (Spa P) :=
  .generateFrom (Set.range fun p : A × A => {x : Spa P | x.1.vle p.1 p.2 ∧ ¬ x.1.vle p.2 0})

namespace Spa

def rationalOpen (P : HuberPair A) (T : Finset A) (s : A) : Set (Spa P) :=
  {x | (∀ t ∈ T, x.1.vle t s) ∧ ¬ x.1.vle s 0}

def IsRational {P : HuberPair A} (U : Set (Spa P)) : Prop :=
  ∃ (T : Finset A) (s : A), IsOpen (Ideal.span (T : Set A) : Set A) ∧ U = rationalOpen P T s

end Spa

variable {K : Type u} [Field K]

def ZariskiRiemannSpace (A : Subring K) : Type u :=
  {R : ValuationSubring K // A ≤ R.toSubring}

instance (A : Subring K) : TopologicalSpace (ZariskiRiemannSpace A) :=
  .generateFrom (Set.range fun x : K => {R : ZariskiRiemannSpace A | x ∈ R.1})

def ZariskiRiemannSpace.sections {A : Subring K}
    (U : TopologicalSpace.Opens (ZariskiRiemannSpace A))
    (_hU : (U : Set (ZariskiRiemannSpace A)).Nonempty) : Subring K :=
  ⨅ R ∈ U, R.1.toSubring

noncomputable def ZariskiRiemannSpace.presheaf (A : Subring K) :
    TopCat.Presheaf CommRingCat (TopCat.of (ZariskiRiemannSpace A)) where
  obj U := CommRingCat.of ((⨅ R ∈ (U.unop : Set (ZariskiRiemannSpace A)), R.1.toSubring).map
    (Pi.constRingHom (U.unop : Set (ZariskiRiemannSpace A)) K))
  map {U V} i := CommRingCat.ofHom <|
    (RingHom.pi fun R : (V.unop : Set (ZariskiRiemannSpace A)) =>
      Pi.evalRingHom (fun _ : (U.unop : Set (ZariskiRiemannSpace A)) => K)
        ⟨R.1, i.unop.le R.2⟩).restrict _ _ (by
      rintro _ ⟨c, hc, rfl⟩
      have hle : (⨅ R ∈ (U.unop : Set (ZariskiRiemannSpace A)), R.1.toSubring) ≤
          ⨅ R ∈ (V.unop : Set (ZariskiRiemannSpace A)), R.1.toSubring :=
        le_iInf₂ fun R hR => iInf₂_le R (i.unop.le hR)
      exact ⟨c, hle hc, rfl⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace PowerSeries

variable {L : Type u} [NormedField L]

/-- The value `|f(x_r)|` at the Gauss point `x_r` of the closed disc `D(x, r)`: the largest
`|aₙ| rⁿ`, where `f = ∑ aₙ (T - x)ⁿ`; for `f = ∑ cₘ Tᵐ` this is `aₙ = ∑ₘ (m choose n) cₘ x^(m - n)`.

The source takes `L` algebraically closed and spherically complete with value group `ℝ_{>0}`,
`f ∈ L⟨T⟩`, `|x| ≤ 1` and `0 < r ≤ 1`, and writes the value as the supremum of `|f(y)|` over the
points `y ∈ L` of the disc. Over an algebraically closed complete nonarchimedean `L` the two agree.
Over a smaller field, such as `ℚ₂`, the disc has too few points and the supremum is not
multiplicative, whereas `|f(x_r)|` as defined here is, over every complete nonarchimedean field.
Outside these hypotheses on `f`, `x` and `r` the value carries no meaning.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Example 2.3.7. -/
noncomputable def gaussPoint (x : L) (r : ℝ≥0) (f : PowerSeries L) : ℝ≥0 :=
  ⨆ n, ‖∑' m, (m.choose n : L) * coeff m f * x ^ (m - n)‖₊ * r ^ n

noncomputable def rank2Point (x : L) (r : ℝ≥0) (plus : Bool) (f : PowerSeries L) :
    WithZero (ℝ≥0ˣ ×ₗ (WithZero (Multiplicative ℤ))ˣ) :=
  let a : ℕ → L := fun n => ∑' m, (m.choose n : L) * coeff m f * x ^ (m - n)
  let M : ℝ≥0 := ⨆ n, ‖a n‖₊ * r ^ n
  let S : Set ℕ := {n | ‖a n‖₊ * r ^ n = M}
  LinearOrderedCommGroupWithZero.inl ℝ≥0 (WithZero (Multiplicative ℤ)) M *
    LinearOrderedCommGroupWithZero.inr ℝ≥0 (WithZero (Multiplicative ℤ))
      (WithZero.exp (if plus then ((sSup S : ℕ) : ℤ) else -((sInf S : ℕ) : ℤ)))

end PowerSeries
