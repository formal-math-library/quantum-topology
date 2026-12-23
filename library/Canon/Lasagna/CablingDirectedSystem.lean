/-
The cabling directed system of a framed link in gl₂ homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.StatementNotions.PairInsertion
import Canon.StatementNotions.StrandPermutation

/-!
# The cabling directed system

The permutations of the parallels of a cable `L(k⁺, k⁻)` act on its `gl₂` Khovanov–Rozansky
homology.  The homology is symmetrised by taking the classes that they fix, and a map between the
homologies of two cables is symmetrised by averaging its values.  The cabling directed system of a
framed link at a class `α` consists of the symmetrised homologies of the cables with `k⁺ - k⁻ = α`
and of the symmetrised maps of the dotted annuli, which add pairs of parallels.

Sullivan and Zhang symmetrise by all permutations of the parallels of a component; Manolescu and
Neithalath only by those that keep the directions.  Both are covered: the permutations of the
parallels of each cable are taken from a group `G`.

## Main definitions

* `Lasagna.parabolicSubgroup k`: the permutations of parallels that keep the directions.
* `Lasagna.symmetrizedKhR K T k G`: the symmetrised homology of a cable, a bigraded vector space.
* `Lasagna.IsCablingDirectedSystem K T G α φ`: the maps `φ` between the symmetrised homologies of
  the cables are the arrows of the cabling directed system.
-/

open scoped Manifold DirectSum
open Metric StatementNotions

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The **parabolic subgroup** of the permutations of the parallels of a cable `L(k⁺, k⁻)`: for
every component the product `𝔖_{k⁺} × 𝔖_{k⁻}` of the symmetric groups of its parallels of either
direction. These are the permutations that permute the similarly oriented parallels of every
component among themselves (`Lasagna.mem_parabolicSubgroup_iff_mapsTo`).

See more: hrw-kirby-color-khovanov p.71 -/
def parabolicSubgroup (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) :=
  Subgroup.pi Set.univ fun i => (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range

section Theory

variable {R : Type w} [CommRing R]

/-- In any lasagna algebra `A`: the classes of bidegree `p` of the cable `L(k⁺, k⁻)` that the
permutations of its parallels in `G` fix. -/
def symmetrizedKhR.InTheory {N : ℕ} (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (G : Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
    (p : ℤ × ℤ) : Submodule R (A.space (cable T k) p) where
  carrier := {v | ∀ σ ∈ G, ∀ f, IsStrandPermutation.InTheory A T σ f → f p v = v}
  add_mem' hv hw σ hσ f hf := by rw [map_add, hv σ hσ f hf, hw σ hσ f hf]
  zero_mem' _ _ f _ := map_zero (f _)
  smul_mem' a v hv σ hσ f hf := by rw [map_smul, hv σ hσ f hf]

/-- In any lasagna algebra `A`: the class `y` of a cable is the average of the images of the class
`x` under the permutations of its parallels in `G`. -/
def IsCablingDirectedSystem.IsAverage {N : ℕ} (A : Theory.{v} R N) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (G : Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
    {d d' : ℤ × ℤ} (x : A.space (cable T k) d) (y : A.space (cable T k) d') : Prop :=
  ∃ f : G → ∀ d : ℤ × ℤ, Module.End R (A.space (cable T k) d),
    (∀ σ, IsStrandPermutation.InTheory A T σ.1 (f σ)) ∧
    Nat.card G • DirectSum.of (fun d => A.space (cable T k) d) d' y =
      ∑ᶠ σ, DirectSum.of (fun d => A.space (cable T k) d) d (f σ d x)

variable (A : Theory.{v} R 2) (T : Knot.Tube L)
  (G : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
  (α : Fin m → ℤ) (φ : ∀ (p : ℤ × ℤ) (k k' : Multiplicity α), k ≤ k' →
    symmetrizedKhR.InTheory A T k.1 (G k.1) (p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i))) →ₗ[R]
      symmetrizedKhR.InTheory A T k'.1 (G k'.1) (p + (0, ∑ i, ((k'.1.1 i : ℤ) + k'.1.2 i))))

/-- In any lasagna algebra `A` with dots of degree two: the maps `φ` between the symmetrised modules
of the cables of class `α` make a functor, and for each further pair of parallels they are the
symmetrised maps of a dotted annulus. -/
def IsCablingDirectedSystem.InTheory : Prop :=
  (∀ p, DirectedSystem _ fun k k' h => φ p k k' h) ∧
  ∀ (k : Multiplicity α) (i : Fin m) (h : k ≤ k.addPair i),
    ∃ ψ, IsPairInsertion.InTheory A T i ψ ∧
      ∀ p v, IsAverage A T (G (k.addPair i).1) (ψ _ v.1) (φ p k (k.addPair i) h v).1

end Theory

variable {F : Type} [Field F]

/-- The `gl₂` Khovanov–Rozansky homology of the cable `L(k⁺, k⁻)`, **symmetrised** with respect to a
group `G` of permutations of the parallels of each component: the bigraded vector space of the
classes that all of them fix. For the action of the permutations on the homology they are the
invariants, which are isomorphic to the coinvariants:
`Lasagna.exists_symmetrizedKhR_equiv_coinvariants`.

See more: ren-willis-khovanov-homology-exotic p.40
See more: sullivan-zhang-kirby-belts-categorified p.24
See more: hrw-kirby-color-khovanov p.71
Convention: `G` may be any group of permutations of the parallels; the pages take all of them, `⊤`, or (HRW p.71) those that keep the directions; `KhR₂` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`. -/
def symmetrizedKhR [CharZero F] (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A})
    (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (G : Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))) : ℤ × ℤ → ModuleCat.{0} F :=
  fun p => ModuleCat.of F (symmetrizedKhR.InTheory K.1 T k G p)

/-- The maps `φ` are the arrows of the **cabling directed system** of a framed link at the class
`α`, a functor from the directed set of the pairs `(k⁺, k⁻)` with `k⁺ - k⁻ = α` to bigraded vector
spaces.  Its value at `(k⁺, k⁻)` is the symmetrised `gl₂` Khovanov–Rozansky homology of the cable
`L(k⁺, k⁻)`, the quantum degree being lowered by the number `|k⁺| + |k⁻|` of parallels.  The arrow
to the cable with a further pair of opposite parallels of the `i`-th component is the symmetrised
map of a dotted annulus born along this component: the map of the annulus followed by the average
over the permutations in `G`.  There is exactly one such system where the maps of permutations and
annuli are determined and commute up to permutations:
`Lasagna.existsUnique_isCablingDirectedSystem`.

See more: ren-willis-khovanov-homology-exotic p.40
See more: sullivan-zhang-kirby-belts-categorified p.24
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: `G` may be any groups of permutations of the parallels, on the pages all permutations, `⊤`; the pairs `(k⁺, k⁻)` stand for the page's `r`, as `(r + α⁺, r + α⁻)` with `α = α⁺ - α⁻`; that there is exactly one `φ` is a theorem. -/
def IsCablingDirectedSystem [CharZero F] (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A})
    (T : Knot.Tube L)
    (G : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
    (α : Fin m → ℤ)
    (φ : ∀ (p : ℤ × ℤ) (k k' : {k : (Fin m → ℕ) × (Fin m → ℕ) // ∀ i, (k.1 i : ℤ) - k.2 i = α i}),
      k ≤ k' → symmetrizedKhR K T k.1 (G k.1) (p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i))) →ₗ[F]
        symmetrizedKhR K T k'.1 (G k'.1) (p + (0, ∑ i, ((k'.1.1 i : ℤ) + k'.1.2 i)))) : Prop :=
  IsCablingDirectedSystem.InTheory K.1 T G α φ

end Lasagna

end
