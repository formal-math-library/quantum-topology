import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# Tor amplitude of semifree dg modules

A semifree module `M` over a connective commutative dg algebra `R` has Tor amplitude `[a, b]` when
its derived tensor product with every discrete module has homology in degrees `a ≤ n ≤ b` only.
As `M` is semifree its base change along a map `R → B` computes the derived tensor product, and
the modules over `H₀(R)` are the modules over the discrete algebras under `R`, so it is enough to
look at those base changes.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- A semifree dg module `M` over a commutative dg algebra `R` has Tor amplitude in `[a, b]`: for
every map to a commutative dg algebra `B` concentrated in degree zero, every cycle of `B ⊗_R M` of
degree outside `[a, b]` is a boundary.

See more: arinkin-gaitsgory-singular-support p.17
Convention: homological degrees, so the source's amplitude from -1 to 0 is from 0 to 1, ends included; R is meant connective, as in the source, and then testing on discrete algebras under R sees every discrete module N as the summand of H₀(R) ⊕ N. -/
def SemifreeModule.HasTorAmplitude {R : CommDGAlgCat.{u} k} (M : SemifreeModule R.obj) (a b : ℤ) :
    Prop :=
  ∀ (B : CommDGAlgCat.{u} k) (φ : R ⟶ B), (∀ n ≠ 0, B.obj.deg n = ⊥) →
    ∀ n ∉ Set.Icc a b, (M.baseChange φ.hom).toDGModule.HomologyVanishes n

end DerivedGeometry
