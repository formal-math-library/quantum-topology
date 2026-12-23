/-
Relative position of vector bundles on a formal disc.
-/
import Canon.Lemmas.AffineGrassmannian.InvariantFactors
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Relative position of two `GL n`-torsors on the disc

A torsor under `GL n` on the disc with coefficients in a ring `R` is the same as a vector bundle
of rank `n`, that is a projective `R⟦X⟧`-module of rank `n`.  An isomorphism between the
restrictions of two such bundles to the punctured disc has, over a field, a relative position: a
dominant coweight of the diagonal torus, read off from bases in which the isomorphism is
diagonal.  Over a ring there is one for each point of the spectrum.

## Main definitions

* `DiscVectorBundle R n`: vector bundles of rank `n` on the disc over `R`.
* `DiscVectorBundle.Modification M N`: isomorphisms over the punctured disc.
* `DiscVectorBundle.relativePosition`: the coweight of a modification over a field.
* `DiscVectorBundle.relativePositionAtPoint`: the coweight at a point of the spectrum.
-/

open scoped LaurentSeries PowerSeries TensorProduct
open Module

noncomputable section

universe u

/-- A vector bundle of rank `n` on the formal disc over a commutative ring `R`: a finite
projective module over `R⟦X⟧` of rank `n` at every prime.

See more: standard textbooks -/
structure DiscVectorBundle (R : Type u) [CommRing R] (n : ℕ) where
  /-- The module of sections. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R⟦X⟧ carrier]
  [finite : Module.Finite R⟦X⟧ carrier]
  [projective : Module.Projective R⟦X⟧ carrier]
  /-- The rank is `n` everywhere. -/
  rankAtStalk_eq : ∀ p, Module.rankAtStalk (R := R⟦X⟧) carrier p = n

namespace DiscVectorBundle

variable {R R' : Type u} [CommRing R] [CommRing R'] {n : ℕ}

instance (M : DiscVectorBundle R n) : AddCommGroup M.carrier := M.addCommGroup

instance (M : DiscVectorBundle R n) : Module R⟦X⟧ M.carrier := M.module

instance (M : DiscVectorBundle R n) : Module.Finite R⟦X⟧ M.carrier := M.finite

instance (M : DiscVectorBundle R n) : Module.Projective R⟦X⟧ M.carrier := M.projective

/-- The sections of a bundle over the punctured disc. -/
abbrev Punctured (M : DiscVectorBundle R n) : Type u :=
  R⸨X⸩ ⊗[R⟦X⟧] M.carrier

/-- An isomorphism of two bundles over the punctured disc. -/
abbrev Modification (M N : DiscVectorBundle R n) : Type u :=
  M.Punctured ≃ₗ[R⸨X⸩] N.Punctured

/-- The dominant coweights of the diagonal torus of `GL n`, for the upper triangular Borel
subgroup: decreasing `n`-tuples of integers. -/
abbrev DominantCoweight (n : ℕ) : Type :=
  { l : Fin n → ℤ // Antitone l }

section Map

variable (f : R →+* R')

/-- The bundle induced by a map of coefficient rings. -/
def map (M : DiscVectorBundle R n) : DiscVectorBundle R' n :=
  letI : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
  { carrier := R'⟦X⟧ ⊗[R⟦X⟧] M.carrier
    rankAtStalk_eq := fun p => by rw [rankAtStalk_baseChange, M.rankAtStalk_eq] }

/-- The map of Laurent series given by a map of coefficient rings. -/
def coeffMap : R⸨X⸩ →+* R'⸨X⸩ :=
  (LaurentSeries.mapCoeffAlgHom f.toIntAlgHom).toRingHom

theorem coeffMap_ofPowerSeries (x : R⟦X⟧) :
    coeffMap f (HahnSeries.ofPowerSeries ℤ R x) =
      HahnSeries.ofPowerSeries ℤ R' (PowerSeries.map f x) := by
  ext m
  simp only [coeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    LaurentSeries.coeff_mapCoeffAlgHom, RingHom.toIntAlgHom_apply]
  cases m with
  | ofNat k => simp [LaurentSeries.coeff_coe_powerSeries]
  | negSucc k =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
    · rintro ⟨j, hj⟩
      simp at hj

/-- The modification induced by a map of coefficient rings. -/
def mapModification {M N : DiscVectorBundle R n} (β : Modification M N) :
    Modification (M.map f) (N.map f) :=
  letI : Algebra R⟦X⟧ R'⟦X⟧ := (PowerSeries.map f).toAlgebra
  letI : Algebra R⸨X⸩ R'⸨X⸩ := (coeffMap f).toAlgebra
  letI : Algebra R⟦X⟧ R'⸨X⸩ :=
    ((algebraMap R'⟦X⟧ R'⸨X⸩).comp (PowerSeries.map f)).toAlgebra
  haveI : IsScalarTower R⟦X⟧ R'⟦X⟧ R'⸨X⸩ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R⟦X⟧ R⸨X⸩ R'⸨X⸩ := IsScalarTower.of_algebraMap_eq fun x =>
    (coeffMap_ofPowerSeries f x).symm
  let e : ∀ M : DiscVectorBundle R n,
      (R'⸨X⸩ ⊗[R'⟦X⟧] (R'⟦X⟧ ⊗[R⟦X⟧] M.carrier)) ≃ₗ[R'⸨X⸩]
        R'⸨X⸩ ⊗[R⸨X⸩] M.Punctured := fun M =>
    TensorProduct.AlgebraTensorModule.cancelBaseChange R⟦X⟧ R'⟦X⟧ R'⸨X⸩ R'⸨X⸩ M.carrier ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R⟦X⟧ R⸨X⸩ R'⸨X⸩ R'⸨X⸩ M.carrier).symm
  e M ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R'⸨X⸩ R'⸨X⸩) β ≪≫ₗ (e N).symm

end Map

section Field

variable {K : Type u} [Field K] {M N : DiscVectorBundle K n}

instance free (M : DiscVectorBundle K n) : Module.Free K⟦X⟧ M.carrier :=
  Module.free_of_flat_of_isLocalRing

theorem finrank_eq (M : DiscVectorBundle K n) : finrank K⟦X⟧ M.carrier = n := by
  have h := M.rankAtStalk_eq ⟨⊥, Ideal.isPrime_bot⟩
  rwa [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at h

/-- The relative position of two bundles on the disc over a field `K`, along an isomorphism `β`
of their restrictions to the punctured disc: the decreasing tuple `l` of integers for which there
are bases `e` of `M` and `f` of `N` with `β (e i) = X ^ l i • f i`.  It exists and is unique
(`InvariantFactors.exists_basis_single`, `InvariantFactors.eq_of_basis_single`).

Convention: the group is `GL n`, its torsors are read as rank `n` bundles; for any field `K` bases over `K⟦X⟧` itself are used, and extending `K`, to an algebraic closure for instance, keeps the value.

See more: standard textbooks -/
def relativePosition (β : Modification M N) : DominantCoweight n :=
  ⟨(InvariantFactors.exists_basis_single β M.finrank_eq N.finrank_eq).choose,
    (InvariantFactors.exists_basis_single β M.finrank_eq N.finrank_eq).choose_spec.1⟩

theorem relativePosition_spec (β : Modification M N) :
    ∃ e : Basis (Fin n) K⟦X⟧ M.carrier, ∃ f : Basis (Fin n) K⟦X⟧ N.carrier,
      InvariantFactors.IsDiagonal β (relativePosition β).1 e f :=
  (InvariantFactors.exists_basis_single β M.finrank_eq N.finrank_eq).choose_spec.2

theorem relativePosition_eq (β : Modification M N) (l : DominantCoweight n)
    (e : Basis (Fin n) K⟦X⟧ M.carrier) (f : Basis (Fin n) K⟦X⟧ N.carrier)
    (h : InvariantFactors.IsDiagonal β l.1 e f) : relativePosition β = l := by
  obtain ⟨e', f', h'⟩ := relativePosition_spec β
  exact Subtype.ext
    (InvariantFactors.eq_of_basis_single β (relativePosition β).2 l.2 h' h)

end Field

/-- The relative position at a point `x` of `Spec R` of an isomorphism `β` of two bundles over the
punctured disc with coefficients in `R`: the relative position of the isomorphism induced over
the residue field at `x`.

Convention: the group is `GL n`, its torsors are read as rank `n` bundles, and the position is taken over the residue field itself, which gives the value found over its algebraic closure.

See more: standard textbooks -/
def relativePositionAtPoint {M N : DiscVectorBundle R n} (β : Modification M N)
    (x : PrimeSpectrum R) : DominantCoweight n :=
  relativePosition (mapModification (algebraMap R x.asIdeal.ResidueField) β)

end DiscVectorBundle
