import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Category.TopCommRingCat
import Mathlib.Topology.LocallyConstant.Algebra

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology
universe u

variable (A : Type u) [CommRing A] [TopologicalSpace A] in
def HuberPair.ofDiscrete [DiscreteTopology A] : HuberPair A where
  isHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_iff.2
    ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      simp only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff]
      exact mem_of_mem_nhds hs⟩⟩⟩⟩
  plus := ⊤
  isRingOfIntegralElements := ⟨isOpen_discrete _,
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
    fun _ _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]; exact mem_of_mem_nhds hU⟩⟩

def HuberPair.IsPseudorigid {O : Type u} [CommRing O] [TopologicalSpace O] {A : Type u}
    [CommRing A] [TopologicalSpace A] (P : HuberPair A) (σ : O →+* A) : Prop :=
  IsTateRing A ∧ Continuous σ ∧ ∃ A₀ : Subring A, A₀.IsRingOfDefinition ∧ Set.range σ ⊆ A₀ ∧
    (∃ M : Finset A, (M : Set A) ⊆ A₀ ∧
      (A₀ : Set A) ⊆ closure (Subring.closure (Set.range σ ∪ M) : Set A)) ∧
    (∃ N : Finset A, Subring.closure ((A₀ : Set A) ∪ N) = ⊤) ∧
    ∃ N' : Finset A, ∀ a, a ∈ P.plus ↔ (Subring.closure
      (Set.range σ ∪ N' ∪ {x | IsTopologicallyNilpotent x})).subtype.IsIntegralElem a

namespace Spa
variable {A : Type u} [CommRing A] [TopologicalSpace A]

def RationalLocalization (_T : Finset A) (s : A) : Type u :=
  Localization.Away s

variable (T : Finset A) (s : A)

instance : CommRing (RationalLocalization T s) :=
  inferInstanceAs (CommRing (Localization.Away s))

instance : Algebra A (RationalLocalization T s) :=
  inferInstanceAs (Algebra A (Localization.Away s))

instance : TopologicalSpace (RationalLocalization T s) :=
  (rationalLocalizationTopology T s).toTopologicalSpace

instance : IsTopologicalRing (RationalLocalization T s) :=
  (rationalLocalizationTopology T s).toIsTopologicalRing

instance : UniformSpace (RationalLocalization T s) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (RationalLocalization T s) :=
  isUniformAddGroup_of_addCommGroup

abbrev RationalCompletion : Type u :=
  UniformSpace.Completion (RationalLocalization T s)

def toRationalCompletion : A →+* RationalCompletion T s :=
  UniformSpace.Completion.coeRingHom.comp (algebraMap A (RationalLocalization T s))

end Spa

namespace AlgebraicGeometry
/-- A locally ringed space with, at every point, a valuation of the stalk whose support is the
maximal ideal. The rings of sections carry no topology. -/
structure ValuedLocallyRingedSpace extends LocallyRingedSpace.{u} where
  valuation (x : carrier) : ValuativeRel (presheaf.stalk x)
  vle_zero_iff (x : carrier) (f : presheaf.stalk x) : (valuation x).vle f 0 ↔ ¬ IsUnit f

structure RationalPreimage {X : TopCat.{u}} {U : Opens X} {A : Type u} [CommRing A]
    [TopologicalSpace A] {P : HuberPair A} (e : U ≃ₜ Spa P) where
  T : Finset A
  s : A
  isOpen_span : IsOpen (Ideal.span (T : Set A) : Set A)
  V : Opens X
  le : V ≤ U
  mem_iff (y : U) : y.1 ∈ V ↔ e y ∈ Spa.rationalOpen P T s

structure ValuedLocallyRingedSpace.AffinoidChart (X : ValuedLocallyRingedSpace.{u}) where
  U : Opens X.carrier
  A : Type u
  [commRing : CommRing A]
  [topologicalSpace : TopologicalSpace A]
  P : HuberPair A
  t2Space : T2Space A
  complete (F : Filter A) : F.NeBot →
    (∀ V ∈ 𝓝 (0 : A), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) → ∃ a, F ≤ 𝓝 a
  e : U ≃ₜ Spa P
  φ : A →+* X.presheaf.obj (op U)
  vle_iff (y : U) (a b : A) : (X.valuation y.1).vle (X.presheaf.germ U y.1 y.2 (φ a))
    (X.presheaf.germ U y.1 y.2 (φ b)) ↔ (e y).1.vle a b
  ψ (W : RationalPreimage e) : Spa.RationalCompletion W.T W.s →+* X.presheaf.obj (op W.V)
  ψ_comp (W : RationalPreimage e) : (ψ W).comp (Spa.toRationalCompletion W.T W.s) =
    (X.presheaf.map (homOfLE W.le).op).hom.comp φ
  exists_restrict (W W' : RationalPreimage e) (h : W'.V ≤ W.V) :
    ∃ ρ : Spa.RationalCompletion W.T W.s →+* Spa.RationalCompletion W'.T W'.s, Continuous ρ ∧
      ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s ∧
      (X.presheaf.map (homOfLE h).op).hom.comp (ψ W) = (ψ W').comp ρ
  exists_germ_eq (y : U) (f : X.presheaf.stalk y.1) : ∃ (W : RationalPreimage e) (hy : y.1 ∈ W.V)
    (g : Spa.RationalCompletion W.T W.s), X.presheaf.germ W.V y.1 hy (ψ W g) = f
  exists_restrict_eq_zero (y : U) (W : RationalPreimage e) (hy : y.1 ∈ W.V)
    (g : Spa.RationalCompletion W.T W.s) : X.presheaf.germ W.V y.1 hy (ψ W g) = 0 →
      ∃ (W' : RationalPreimage e) (_ : W'.V ≤ W.V) (_ : y.1 ∈ W'.V)
        (ρ : Spa.RationalCompletion W.T W.s →+* Spa.RationalCompletion W'.T W'.s), Continuous ρ ∧
        ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s ∧ ρ g = 0
  isOpen_not_vle (W : RationalPreimage e) (y : U) (hy : y.1 ∈ W.V)
    (b : Spa.RationalCompletion W.T W.s) : IsOpen {g : Spa.RationalCompletion W.T W.s |
      ¬ (X.valuation y.1).vle (X.presheaf.germ W.V y.1 hy (ψ W b))
        (X.presheaf.germ W.V y.1 hy (ψ W g))}

attribute [instance] ValuedLocallyRingedSpace.AffinoidChart.commRing
  ValuedLocallyRingedSpace.AffinoidChart.topologicalSpace

abbrev ConstantAdicSpace (S : Profinite.{u}) : Type u :=
  letI : TopologicalSpace (LocallyConstant S ℤ) := ⊥
  haveI : DiscreteTopology (LocallyConstant S ℤ) := ⟨rfl⟩
  Spa (HuberPair.ofDiscrete (LocallyConstant S ℤ))
end AlgebraicGeometry

namespace PadicInt
variable (p : ℕ) [Fact p.Prime]

def affinoidNbhd : Set (@AlgebraicGeometry.Cont (PowerSeries ℤ_[p]) _
    (Ideal.span {(p : PowerSeries ℤ_[p]), PowerSeries.X}).adicTopology) :=
  {x | (∀ a, x.1.vle a 1) ∧ x.1.vle (p : PowerSeries ℤ_[p]) PowerSeries.X ∧
    ¬ x.1.vle PowerSeries.X 0}

def affinoidNbhdRing : Σ R : TopCommRingCat.{0}, PowerSeries ℤ_[p] →+* R :=
  letI := (Ideal.span {(p : PowerSeries ℤ_[p]), PowerSeries.X}).adicTopology
  ⟨TopCommRingCat.of (Spa.RationalCompletion {(p : PowerSeries ℤ_[p])} PowerSeries.X),
    Spa.toRationalCompletion _ _⟩
end PadicInt
