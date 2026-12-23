/-
The Milnor torsion of a finite CW complex.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Topology.MaximalAbelianCovering
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Milnor torsion

Let `X` be a finite connected CW complex and `H = H₁(X) / Tors H₁(X)`, written multiplicatively.
The group ring `ℤ[H]` is a domain, with field of fractions `Q(ℤ[H])`.  The Milnor torsion of `X`
is the Reidemeister torsion of `X` with coefficients in `Q(ℤ[H])`: the torsion of the cellular
chain complex of the covering of `X` with group `H`, tensored with `Q(ℤ[H])`, and `0` when this
complex is not acyclic.  It is defined up to sign and up to multiplication by elements of `H`.

## Main definitions

* `Topology.CWComplex.milnorHom X`: the ring homomorphism `ℤ[H₁(X)] → Q(ℤ[H])`.
* `Topology.CWComplex.IsMilnorTorsion τ`: the element `τ` of `Q(ℤ[H])` is a Milnor torsion of
  the finite connected CW complex `X`.
-/

universe u

open CategoryTheory AlgebraicTopology

/-- A torsion-free commutative group has unique products: two non-empty finite subsets lie in a
finitely generated subgroup, which has unique products.  Hence the group ring of such a group
over a domain is a domain. -/
instance (priority := low) UniqueProds.of_isMulTorsionFree {G : Type*} [CommGroup G]
    [IsMulTorsionFree G] : UniqueProds G where
  uniqueMul_of_nonempty {A B} hA hB := by
    classical
    let K : Subgroup G := Subgroup.closure ((A ∪ B : Finset G) : Set G)
    have hAK : ∀ a ∈ A, a ∈ K := fun a ha =>
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ ha))
    have hBK : ∀ b ∈ B, b ∈ K := fun b hb =>
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hb))
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    have hA' : (A.subtype (· ∈ K)).Nonempty :=
      ⟨⟨a₀, hAK a₀ ha₀⟩, Finset.mem_subtype.mpr ha₀⟩
    have hB' : (B.subtype (· ∈ K)).Nonempty :=
      ⟨⟨b₀, hBK b₀ hb₀⟩, Finset.mem_subtype.mpr hb₀⟩
    obtain ⟨a, ha, b, hb, hu⟩ := UniqueProds.uniqueMul_of_nonempty hA' hB'
    refine ⟨a, Finset.mem_subtype.mp ha, b, Finset.mem_subtype.mp hb, ?_⟩
    intro x y hx hy hxy
    have h := hu (a := ⟨x, hAK x hx⟩) (b := ⟨y, hBK y hy⟩) (Finset.mem_subtype.mpr hx)
      (Finset.mem_subtype.mpr hy) (Subtype.ext hxy)
    exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩

namespace Topology.CWComplex

/-- The ring homomorphism from the group ring `ℤ[H₁(X)]` to the field of fractions `Q(ℤ[H])` of
the group ring of `H = H₁(X) / Tors H₁(X)`: it sends a homology class to its class modulo
torsion, an element of `H ⊆ ℤ[H] ⊆ Q(ℤ[H])`. -/
noncomputable def milnorHom (X : Type u) [TopologicalSpace X] :
    MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+*
    FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) :=
  (algebraMap (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) _).comp
    (MonoidAlgebra.mapDomainRingHom ℤ
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (AddCommGroup.torsion _))))

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- The element `τ` of the field of fractions `Q(ℤ[H])` is a Milnor torsion of the finite connected
CW complex `X`, where `H = H₁(X) / Tors H₁(X)` is written multiplicatively: `τ` is a Reidemeister
torsion of `X` for a maximal abelian covering `X̃ → X` and the ring homomorphism
`ℤ[H₁(X)] → ℤ[H] → Q(ℤ[H])` induced by the projection `H₁(X) → H`.  That is, `τ` is the torsion
of the complex `Q(ℤ[H]) ⊗ C_*(X̃)` based by lifts of the cells of `X`, for some choice of the
lifts, of their orientations and of their order, and `τ = 0` if this complex is not acyclic.

The quotient `X̂` of `X̃` by the torsion subgroup is the covering of `X` with group `H` whose
monodromy is the projection of the fundamental group onto `H`, its cellular chain complex is
`ℤ[H] ⊗ C_*(X̃)`, and therefore `Q(ℤ[H]) ⊗ C_*(X̃) = Q(ℤ[H]) ⊗ C_*(X̂)`.

See more: hutchings-lee-circle-valued-morse-sw p.32
Convention: a relation, true of every representative of the torsion, which the source defines up to sign and `H`; `X` is connected, as in the source; the covering with group `H` is replaced by a maximal abelian covering, with scalars extended along `H₁(X) → H`; a non-acyclic complex has torsion `0`. -/
def IsMilnorTorsion [ConnectedSpace X]
    (τ : FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E)
    (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E)
    (p : C(E, X)) (hp : IsMaximalAbelianCovering p),
    IsReidemeisterTorsion hp.1.toMultiplicative (milnorHom X) τ

end Topology.CWComplex
