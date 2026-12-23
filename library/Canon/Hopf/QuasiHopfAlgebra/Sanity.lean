import Canon.Hopf.QuasiHopfAlgebra
import Canon.Hopf.QuasiBialgebra.Sanity

namespace Hopf

namespace QuasiHopfAlgebra

open TensorProduct QuasiBialgebra

universe u v w

section General

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- Link. The quasi-bialgebra under a quasi-Hopf algebra is quasi-Hopf in the sense of
`QuasiBialgebra.IsQuasiHopf`. -/
theorem isQuasiHopf_toQuasiBialgebra (Q : QuasiHopfAlgebra k H) :
    Q.toQuasiBialgebra.IsQuasiHopf :=
  let ⟨S, α, β, h1, h2, h3, h4, h5, h6, hS⟩ := Q.exists_antipode
  ⟨S, α, β, ⟨h1, h2, h3, h4, h5, h6⟩, hS⟩

/-- A quasi-bialgebra that is quasi-Hopf in the sense of `QuasiBialgebra.IsQuasiHopf`,
as a quasi-Hopf algebra. -/
def ofIsQuasiHopf (Q : QuasiBialgebra k H) (h : Q.IsQuasiHopf) : QuasiHopfAlgebra k H :=
  { Q with
    exists_antipode :=
      let ⟨S, α, β, ⟨h1, h2, h3, h4, h5, h6⟩, hS⟩ := h
      ⟨S, α, β, h1, h2, h3, h4, h5, h6, hS⟩ }

/-- The underlying quasi-bialgebra has an antipode `(S, α, β)`, in the sense of
`QuasiBialgebra.IsAntipode`, with `S` bijective. -/
theorem exists_isAntipode_bijective (Q : QuasiHopfAlgebra k H) :
    ∃ (S : H →ₗ[k] H) (α β : H), Q.toQuasiBialgebra.IsAntipode S α β ∧ Function.Bijective S :=
  isQuasiHopf_toQuasiBialgebra Q

/-- Link. The quasi-bialgebras that underlie a quasi-Hopf algebra are exactly those with an
antipode, in the sense of `QuasiBialgebra.IsAntipode`, whose map is bijective. -/
theorem exists_toQuasiBialgebra_eq_iff (Q : QuasiBialgebra k H) :
    (∃ Q' : QuasiHopfAlgebra k H, Q'.toQuasiBialgebra = Q) ↔
      ∃ (S : H →ₗ[k] H) (α β : H), Q.IsAntipode S α β ∧ Function.Bijective S :=
  ⟨by rintro ⟨Q', rfl⟩; exact isQuasiHopf_toQuasiBialgebra Q', fun h => ⟨ofIsQuasiHopf Q h, rfl⟩⟩

/-- Every antipode of a quasi-Hopf algebra is bijective, not only the one that exists by
definition. -/
theorem bijective_of_isAntipode (Q : QuasiHopfAlgebra k H) {S : H →ₗ[k] H} {α β : H}
    (h : Q.toQuasiBialgebra.IsAntipode S α β) : Function.Bijective S :=
  h.isQuasiHopf_iff.1 (isQuasiHopf_toQuasiBialgebra Q)

/-- The antipode of a quasi-Hopf algebra is unique up to a unique unit: two antipodes
`(S, α, β)` and `(S', α', β')` are related by `S' a = u * S a * u⁻¹`, `α' = u * α` and
`β' = β * u⁻¹` for exactly one invertible `u`. -/
theorem existsUnique_unit_of_isAntipode (Q : QuasiHopfAlgebra k H) {S S' : H →ₗ[k] H}
    {α β α' β' : H} (h : Q.toQuasiBialgebra.IsAntipode S α β)
    (h' : Q.toQuasiBialgebra.IsAntipode S' α' β') :
    ∃! u : Hˣ, (∀ a : H, S' a = u * S a * ((u⁻¹ : Hˣ) : H)) ∧ α' = u * α ∧
      β' = β * ((u⁻¹ : Hˣ) : H) :=
  h.existsUnique_unit h'

end General

section Hopf

variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A Hopf algebra with bijective antipode is a quasi-Hopf algebra, with associator `1`, its
own comultiplication and counit, and the antipode `(S, 1, 1)`. -/
theorem exists_of_hopfAlgebra (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    ∃ Q : QuasiHopfAlgebra k H, Q.toQuasiBialgebra = ofBialgebra k H ∧
      Q.toQuasiBialgebra.IsAntipode (HopfAlgebra.antipode k) 1 1 :=
  ⟨ofIsQuasiHopf (ofBialgebra k H) ((isQuasiHopf_ofBialgebra_iff k H).2 hS), rfl,
    isAntipode_ofBialgebra k H⟩

/-- Conversely a Hopf algebra whose antipode is not bijective is no quasi-Hopf algebra with its
own comultiplication, counit and associator `1`. -/
theorem not_exists_of_hopfAlgebra (hS : ¬ Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    ¬ ∃ Q : QuasiHopfAlgebra k H, Q.toQuasiBialgebra = ofBialgebra k H := by
  rintro ⟨Q, hQ⟩
  exact hS ((isQuasiHopf_ofBialgebra_iff k H).1 (hQ ▸ isQuasiHopf_toQuasiBialgebra Q))

/-- The group algebra of any group is a quasi-Hopf algebra. -/
theorem exists_monoidAlgebra (G : Type w) [Group G] :
    ∃ Q : QuasiHopfAlgebra k (MonoidAlgebra k G),
      Q.toQuasiBialgebra = ofBialgebra k (MonoidAlgebra k G) :=
  ⟨ofIsQuasiHopf _ (isQuasiHopf_ofBialgebra_monoidAlgebra k G), rfl⟩

end Hopf

section Fun

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The function algebra of a finite group with a normalised 3-cocycle `ω` as associator is a
quasi-Hopf algebra. -/
theorem exists_ofCocycle {G : Type v} [Fintype G] [DecidableEq G] [Group G]
    (ω : G → G → G → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) :
    ∃ Q : QuasiHopfAlgebra k (G → k), Q.toQuasiBialgebra = ofCocycle ω hω hn :=
  ⟨ofIsQuasiHopf _ (isQuasiHopf_ofCocycle ω hω hn), rfl⟩

/-- A quasi-Hopf algebra that is not a Hopf algebra: the functions on the group of order two
with the associator of value `-1` at `(-1, -1, -1)`. Its associator is not `1`, the identity
with `α = β = 1` is not an antipode, and `(id, α, 1)` with `α (-1) = -1` is one. -/
theorem exists_sign (h : (-1 : k) ≠ 1) :
    ∃ Q : QuasiHopfAlgebra k (ℤˣ → k), Q.toQuasiBialgebra = signQuasiBialgebra k ∧
      Q.associator ≠ 1 ∧ ¬ Q.toQuasiBialgebra.IsAntipode LinearMap.id 1 1 ∧
      Q.toQuasiBialgebra.IsAntipode LinearMap.id
        (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) 1 :=
  ⟨ofIsQuasiHopf (signQuasiBialgebra k) ⟨_, _, _, isAntipode_sign, Function.bijective_id⟩, rfl,
    signQuasiBialgebra_associator_ne_one h, not_isAntipode_sign_id h, isAntipode_sign⟩

/-- On the quasi-Hopf algebra of `exists_sign` the triple `(id, 1, β)` with `β (-1) = -1` is
an antipode as well: the cocycle fixes only the product `α β`. -/
theorem isAntipode_sign_one_left :
    (signQuasiBialgebra k).IsAntipode LinearMap.id 1
      (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) := by
  have h := (isAntipode_inv_iff (k := k) (FunAlg.signCocycle k) FunAlg.signCocycle_cocycle
    FunAlg.signCocycle_normalised 1
    (fun g : ℤˣ => (((FunAlg.signCocycle k g g⁻¹ g)⁻¹ : kˣ) : k))).2 fun g => by simp
  have h' : (fun g : ℤˣ => g⁻¹) = id := by
    funext g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  have hβ : (fun g : ℤˣ => (((FunAlg.signCocycle k g g⁻¹ g)⁻¹ : kˣ) : k)) =
      fun g : ℤˣ => if g = -1 then (-1 : k) else 1 := by
    funext g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FunAlg.signCocycle]
  rw [h', hβ, show funPull k (id : ℤˣ → ℤˣ) = FunAlg.pull k id from rfl,
    ← FunAlg.id_eq_pull] at h
  exact h

/-- The functions on the multiplicative monoid of the integers modulo two, a bialgebra, carry
no quasi-Hopf algebra with this comultiplication and counit and associator `1`: the element
`0` of the monoid has no inverse. -/
theorem not_exists_ofMonoid_zmod_two :
    ¬ ∃ Q : QuasiHopfAlgebra k (ZMod 2 → k), Q.toQuasiBialgebra = ofMonoid k (ZMod 2) := by
  rintro ⟨Q, hQ⟩
  exact not_isQuasiHopf_zmod_two (hQ ▸ isQuasiHopf_toQuasiBialgebra Q)

/-- For a finite monoid `M`, the bialgebra of functions on `M` underlies a quasi-Hopf algebra
exactly when `M` is a group. -/
theorem exists_ofMonoid_iff {M : Type v} [Fintype M] [DecidableEq M] [Monoid M] :
    (∃ Q : QuasiHopfAlgebra k (M → k), Q.toQuasiBialgebra = ofMonoid k M) ↔
      ∀ m : M, IsUnit m :=
  ⟨by rintro ⟨Q, hQ⟩; exact isQuasiHopf_ofMonoid_iff.1 (hQ ▸ isQuasiHopf_toQuasiBialgebra Q),
    fun h => ⟨ofIsQuasiHopf _ (isQuasiHopf_ofMonoid_iff.2 h), rfl⟩⟩

end Fun

end QuasiHopfAlgebra

end Hopf
