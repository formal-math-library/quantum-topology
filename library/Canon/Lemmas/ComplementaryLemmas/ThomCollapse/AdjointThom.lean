/-
The points of the Thom space of an adjoint bundle.
-/
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer

/-!
# The points of the Thom space of an adjoint bundle

Besides its base point, the Thom space of the adjoint bundle `P ×_G 𝔤` has the points `[x, X]` of
the bundle, and `[x, X] = [y, Y]` exactly when some element of `G` carries `(x, X)` to `(y, Y)`.

## Main results

* `ComplementaryLemmas.adjointThom_eq_pt_or`: every point is the base point or a point of the bundle.
* `ComplementaryLemmas.adjointThomMk_ne_pt`: the points of the bundle are not the base point.
* `ComplementaryLemmas.adjointThomMk_eq_iff`: when two points of the bundle agree.
-/

universe t

open CategoryTheory Unitary OnePoint

namespace ComplementaryLemmas

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G : Subgroup (unitary A)}
  {P : Action TopCat.{t} G}

/-- The points at infinity are the base point. -/
theorem adjointThom_infty (x : P.V) :
    (Quot.mk _ (.inl (x, ∞)) : (adjointThom G P).right) = (adjointThom G P).pt :=
  Quot.sound (.infty x)

/-- Every point of the Thom space is the base point or a point `[x, X]`. -/
theorem adjointThom_eq_pt_or (q : (adjointThom G P).right) :
    q = (adjointThom G P).pt ∨ ∃ x X, q = adjointThomMk G x X := by
  obtain ⟨⟨x, X⟩ | _, rfl⟩ := Quot.exists_rep q
  · induction X using OnePoint.rec with
    | infty => exact .inl (adjointThom_infty x)
    | coe X => exact .inr ⟨x, X, rfl⟩
  · exact .inl rfl

/-- The pairs in one orbit of the diagonal action, as a setoid. -/
def adjointOrbit (P : Action TopCat.{t} G) : Setoid (P.V × lieAlgebra G) where
  r a b := ∃ g : G, (P.ρ g).hom a.1 = b.1 ∧ adjointRep G g a.2 = b.2
  iseqv :=
    { refl a := ⟨1, by rw [map_one]; rfl, by rw [map_one]; rfl⟩
      symm := by
        rintro ⟨x, X⟩ ⟨y, Y⟩ ⟨g, h, h'⟩
        dsimp only at h h'
        subst h h'
        refine ⟨g⁻¹, ?_, ?_⟩
        · change (P.ρ g ≫ P.ρ g⁻¹).hom x = x
          rw [show P.ρ g ≫ P.ρ g⁻¹ = P.ρ (g⁻¹ * g) from (map_mul P.ρ _ _).symm, inv_mul_cancel,
            map_one]
          rfl
        · change (adjointRep G g⁻¹ * adjointRep G g) X = X
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
      trans := by
        rintro ⟨x, X⟩ ⟨y, Y⟩ ⟨z, Z⟩ ⟨g, h, h'⟩ ⟨k, h'', h'''⟩
        dsimp only at h h' h'' h'''
        subst h h' h'' h'''
        exact ⟨k * g, by rw [map_mul]; rfl, by rw [map_mul]; rfl⟩ }

/-- The orbit of a point of the bundle, and nothing for the base point. -/
def adjointThomOrbit (q : (adjointThom G P).right) : Option (Quotient (adjointOrbit P)) :=
  Quot.lift (Sum.elim (fun p : P.V × OnePoint (lieAlgebra G) =>
      Option.map (fun X => Quotient.mk (adjointOrbit P) (p.1, X)) p.2) fun _ => none) (by
    rintro _ _ (⟨g, x, X⟩ | x)
    · exact congrArg Option.some (Quotient.sound ⟨g, rfl, rfl⟩)
    · rfl) q

/-- The points of the bundle are not the base point. -/
theorem adjointThomMk_ne_pt (x : P.V) (X : lieAlgebra G) :
    adjointThomMk G x X ≠ (adjointThom G P).pt := fun h =>
  Option.some_ne_none (Quotient.mk (adjointOrbit P) (x, X)) (congrArg adjointThomOrbit h)

/-- Two points of the bundle agree exactly when an element of the group carries one pair to the
other. -/
theorem adjointThomMk_eq_iff {x y : P.V} {X Y : lieAlgebra G} :
    adjointThomMk G x X = adjointThomMk G y Y ↔
      ∃ g : G, (P.ρ g).hom x = y ∧ adjointRep G g X = Y := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : Option.some (Quotient.mk (adjointOrbit P) (x, X)) =
      Option.some (Quotient.mk (adjointOrbit P) (y, Y)) := congrArg adjointThomOrbit h
    exact Quotient.exact (Option.some.inj h')
  · rintro ⟨g, rfl, rfl⟩
    exact Quot.sound (.act g x X)

end ComplementaryLemmas
