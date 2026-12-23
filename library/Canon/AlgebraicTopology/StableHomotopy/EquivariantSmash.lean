import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.AlgebraicTopology.StableHomotopy.Smash

/-!
# The smash product of a naive equivariant spectrum with a space

For a naive `G`-spectrum `X` and a space `Z` with a continuous action of `G` and an invariant
subset `A`, the `G`-spectrum `X ∧ (Z/A)` has the underlying spectrum of
`SequentialSpectrum.smashPair`, with `G` acting diagonally. This is the smash product of
Freed–Hopkins §6.2 in the case of a spectrum and a space; it gives the suspension `ΣX`
(trivial action on the circle) and the smash products with representation spheres.

## Main definitions

* `GSpectrum.smashPair X Z A ρ hρ hA z₀`: the `G`-spectrum `X ∧ (Z/A)`, for an action `ρ` of `G`
  on `Z`.
* `GSpectrum.suspension X`: the suspension `ΣX = X ∧ S¹`, with the trivial action on `S¹`, and
  `GSpectrum.suspensionMk X n`: the quotient map `X_n × I → X_n ∧ S¹`.
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- The naive `G`-spectrum `X ∧ (Z/A)`, for a naive `G`-spectrum `X`, a space `Z` with a continuous
action `ρ` of `G` and a subset `A` of `Z` that the action preserves: the spectrum
`SequentialSpectrum.smashPair`, whose `n`-th space is the quotient of `X_n × Z` collapsing
`{base} × Z ∪ X_n × A`, with the diagonal action `g • [x, z] = [g • x, g • z]`. -/
def smashPair (X : GSpectrum.{u} G) (Z : Type) [TopologicalSpace Z] (A : Set Z)
    (ρ : G →* Equiv.Perm Z) (hρ : Continuous fun p : G × Z => ρ p.1 p.2)
    (hA : ∀ g, ∀ z ∈ A, ρ g z ∈ A) (z₀ : Z) : GSpectrum.{u} G where
  toSequentialSpectrum := X.toSequentialSpectrum.smashPair Z A z₀
  act n g := Quot.map (fun p : X.space n × Z => (X.act n g p.1, ρ g p.2)) fun p q h =>
    have key (r : X.space n × Z) (hr : X.toSequentialSpectrum.IsCollapsed Z A n r) :
        X.toSequentialSpectrum.IsCollapsed Z A n (X.act n g r.1, ρ g r.2) :=
      hr.imp (fun h => (congrArg (X.act n g) h).trans (X.act_base n g)) (hA g r.2)
    ⟨key p h.1, key q h.2⟩
  act_one n := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext (X.act_one n p.1)
    (by rw [map_one]; rfl))
  act_mul n g h := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext (X.act_mul n g h p.1)
    (by rw [map_mul]; rfl))
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
    (((X.continuous_act n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hρ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  act_base n g := X.toSequentialSpectrum.smashSpace_eq_base z₀ (Or.inl (X.act_base n g))
  act_structMap n g t := Quot.ind fun p =>
    congrArg (Quot.mk _) (Prod.ext (X.act_structMap n g t p.1) rfl)

/-- The suspension `ΣX = X ∧ S¹` of a naive `G`-spectrum: the suspension of the underlying
spectrum, whose `n`-th space is `X_n ∧ S¹` with `S¹` the interval with its ends collapsed, and
`G` acts through `X_n` alone, trivially on the circle. The `k`-fold suspension `Σ^k X` is its
`k`-th iterate.

See more: freed-hopkins-reflection-positivity-invertible-phases p.43
See more: schwede-symmetric-spectra p.24
Convention: the spectrum is sequential, one of the two cases of the source, whose clause on the symmetric groups concerns the other, symmetric, case; the new circle is the right factor `X_n ∧ S¹` -/
def suspension (X : GSpectrum.{u} G) : GSpectrum.{u} G :=
  X.smashPair I {0, 1} 1 continuous_snd (fun _ _ h => h) 0

/-- The quotient map `X_n × I → X_n ∧ S¹` onto the `n`-th space of the suspension of a naive
`G`-spectrum, sending a point `(x, t)` to its class `[x, t]`. -/
def suspensionMk (X : GSpectrum.{u} G) (n : ℕ) : C(X.space n × I, X.suspension.space n) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

end GSpectrum
