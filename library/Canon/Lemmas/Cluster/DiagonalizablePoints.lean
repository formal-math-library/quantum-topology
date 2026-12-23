import Canon.AlgebraicGeometry.Group.LatticeTorus

/-!
# Integral points of the torus of a lattice

The morphisms `Spec ℤ ⟶ Hom(A, G_m)` are the ring homomorphisms `ℤ[A] → ℤ`, that is the group
homomorphisms from `A` to the units `{1, -1}` of `ℤ`. For `A` free of rank `n` there are `2 ^ n`
of them, so the number of integral points of a split torus gives its rank.
-/

open CategoryTheory Opposite

namespace AlgebraicGeometry

/-- The torus `Hom(A, G_m)` of a lattice `A` free of rank `n` has `2 ^ n` integral points: they
are the homomorphisms from `A` to the group `{1, -1}` of units of `ℤ`. -/
theorem natCard_points_torusOfLattice {ι A : Type} [Finite ι] [AddCommGroup A]
    (b : Module.Basis ι ℤ A) :
    Nat.card (Spec (CommRingCat.of ℤ) ⟶ (torusOfLattice A).X.left) = 2 ^ Nat.card ι := by
  have e : (Spec (CommRingCat.of ℤ) ⟶ (torusOfLattice A).X.left) ≃ (A →+ Additive ℤˣ) :=
    (Spec.homEquiv (R := CommRingCat.of (AddMonoidAlgebra ℤ A)) (S := CommRingCat.of ℤ)).trans <|
      (⟨CommRingCat.Hom.hom, CommRingCat.ofHom, fun _ => rfl, fun _ => rfl⟩ :
        (CommRingCat.of (AddMonoidAlgebra ℤ A) ⟶ CommRingCat.of ℤ) ≃
          (AddMonoidAlgebra ℤ A →+* ℤ)).trans <|
      (RingHom.equivIntAlgHom _ _).trans <| (AddMonoidAlgebra.lift ℤ ℤ A).symm.trans <|
      (⟨MonoidHom.toHomUnits, fun g => (Units.coeHom ℤ).comp g,
        fun f => by ext x; simp, fun g => by ext x; simp⟩ :
        (Multiplicative A →* ℤ) ≃ (Multiplicative A →* ℤˣ)).trans MonoidHom.toAdditiveRight
  rw [Nat.card_congr e,
    Nat.card_congr ((addMonoidHomLequivInt ℤ).toEquiv.trans (b.constr ℤ).symm.toEquiv),
    Nat.card_fun, Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card, Fintype.card_units_int]

end AlgebraicGeometry
