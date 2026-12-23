/-
The weight system of a Lie algebra with a representation on chord diagrams on several circles.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.ChordDiagram.LieStateSum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The weight system `W_{g,ρ}` on chord diagrams on circles

Let `L` be a Lie algebra with an invariant form `B`, let `b` be a basis of `L` that is orthonormal
for `B` and `ρ` a representation of `L` on `V`.  A state gives a basis element to every chord of a
chord diagram on `m` circles; the product of the operators met along each circle has a trace, and
the sum over the states of the products of these traces respects the four-term relations.  On the
completed space it gives a power series, the degree becoming the exponent of `h`.

## Main definitions

* `ChordDiagram.lieWeightSystem B hB b hb ρ m`: the functional on `ChordDiagram.Space K m`.
* `ChordDiagram.lieWeightSeries B hB b hb ρ m`: the map from the completed space to `K⟦h⟧`.
-/

noncomputable section

namespace ChordDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (ρ : L →ₗ⁅K⁆ Module.End K V)

/-- The weight system `W_{g,ρ}` on chord diagrams on `m` oriented circles modulo the four-term
relations, for a Lie algebra with an invariant form `B`, a basis `b` orthonormal for `B` and a
representation `ρ` on a module `V`, meant to be finite and free.

A state `σ` of a diagram gives an element `b (σ a)` of the basis to each chord `a`.  On each
circle one multiplies the operators `ρ (b (σ a))` over the chord ends `a`, in the order in which
they are met along the orientation from any starting point, and takes the trace on `V`; these
traces are multiplied over the circles and summed over the states.  The value depends only on the
diagram and respects the four-term relations, as the form is invariant.

See more: le-murakami-universal-vk p.21
Convention: any invariant form with an orthonormal basis over a commutative ring, generalising the Killing form of a simple complex Lie algebra; the source's `V` is finite-dimensional, and for `V` without a finite basis, outside its domain, `LinearMap.trace` is `0`, so every circle contributes the factor `0`. -/
def lieWeightSystem (m : ℕ) : Space K m →ₗ[K] K :=
  Submodule.liftQ (fourTerm K m)
    (Finsupp.linearCombination K (OnCircles.lift (lieStateSum (m := m) b ρ)))
    (Submodule.span_le.2 <| by
      rintro _ ⟨w, p, q, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      have hlift : ∀ (u : Fin m → List ℕ) (hu : IsCode u),
          OnCircles.lift (lieStateSum (m := m) b ρ) (OnCircles.mk u hu) = lieStateSum b ρ u :=
        fun u hu => OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ ρ u r)
          (fun u f _ hf => lieStateSum_map _ ρ u f hf) hu
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul, hlift]
      exact lieStateSum_fourTerm B hB b hb ρ w p q c₁ c₂ i₁ i₂ h₁ ha₁ ha₂ hne)

/-- The weight system `W_{g,ρ}` on the completed space of chord diagrams on `m` circles, with
values in power series in `h`: the coefficient of `h ^ d` is the value of
`ChordDiagram.lieWeightSystem` at the term of degree `d`, so that a diagram with `d` chords
goes to its state sum times `h ^ d`.

See more: le-murakami-universal-vk p.21
Convention: any invariant form with an orthonormal basis over a commutative ring, generalising the Killing form of a simple complex Lie algebra; the source's `V` is finite-dimensional, and for `V` without a finite basis, outside its domain, `LinearMap.trace` is `0`, so every circle contributes the factor `0`. -/
def lieWeightSeries (m : ℕ) : Space.Completed K m →ₗ[K] PowerSeries K where
  toFun x := PowerSeries.mk fun d => lieWeightSystem B hB b hb ρ m (x.term d)
  map_add' x y := by
    ext d
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact map_add (lieWeightSystem B hB b hb ρ m) (x.term d) (y.term d)
  map_smul' a x := by
    ext d
    rw [RingHom.id_apply, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact map_smul (lieWeightSystem B hB b hb ρ m) a (x.term d)

end ChordDiagram

end
