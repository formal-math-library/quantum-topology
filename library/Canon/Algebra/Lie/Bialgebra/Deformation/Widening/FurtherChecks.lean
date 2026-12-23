import Mathlib.Algebra.Lie.OfAssociative

universe u v w

namespace LieRepresentationAgreement

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie module structure on `V` is exactly an action of `L` through a Lie algebra map
`π : L → End_R V` into the `R`-linear endomorphisms with the commutator bracket: given a bracket
action `[LieRingModule L V]`, `LieModule R L V` holds if and only if some Lie algebra map `π`
has `π x m = ⁅x, m⁆` for all `x` and `m`. The forward map is `LieModule.toEnd`.

Widths against a textbook definition: the scalars `R` are any commutative ring, not only a
field; `V` is any `R`-module, of any dimension, not assumed free; the datum in the base library
is the bracket `⁅x, m⁆`, and `LieModule` is the proposition that it is `R`-bilinear, so a
representation is a `LieRingModule` instance together with a `LieModule` proof.
Catalogue: rt-def-representation-lie-algebra. -/
theorem lieModule_iff_exists_lieHom (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V] :
    LieModule R L V ↔ ∃ π : L →ₗ⁅R⁆ Module.End R V, ∀ x m, π x m = ⁅x, m⁆ := by
  constructor
  · intro _
    exact ⟨LieModule.toEnd R L V, fun x m => LieModule.toEnd_apply_apply R L V x m⟩
  · rintro ⟨π, hπ⟩
    exact
      { smul_lie := fun t x m => by rw [← hπ, ← hπ, map_smul, LinearMap.smul_apply]
        lie_smul := fun t x m => by rw [← hπ, ← hπ, map_smul] }

/-- Every Lie algebra map `π : L → End_R V` is a representation in the base library's encoding,
and that encoding gives `π` back: pull the tautological action of `Module.End R V` on `V` back
along `π` (the bracket `⁅x, m⁆ := π x m` of `LieRingModule.compLieHom`, a Lie module by
`LieModule.compLieHom`); its map `LieModule.toEnd` is `π` itself. With
`lieModule_iff_exists_lieHom` this makes representations in the two encodings the same thing.

Widths: as in `lieModule_iff_exists_lieHom`, `R` is any commutative ring and `V` any
`R`-module. Catalogue: rt-def-representation-lie-algebra. -/
theorem toEnd_compLieHom (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
    (π : L →ₗ⁅R⁆ Module.End R V) :
    @LieModule.toEnd R L V _ _ _ _ _ (LieRingModule.compLieHom V π)
      (LieModule.compLieHom V π) = π :=
  LieHom.ext fun _ => LinearMap.ext fun _ => rfl

/-- The action `π(x) = ⁅x, ·⁆` of a `LieRingModule` sends brackets to commutators:
`π([x, y]) = π(x) π(y) - π(y) π(x)`, read on a vector `m`. It follows from the class's
Leibniz field; the base library states it as `lie_lie`.

Widths: `LieRingModule` is an action of a Lie ring, with no ring of scalars and no linearity
beyond additivity; it is wider than a representation of a Lie algebra over a field, which is a
`LieRingModule` together with `LieModule` (see `lieModule_iff_exists_lieHom`).
Catalogue: rt-def-representation-lie-algebra. -/
theorem lie_lie_eq_commutator (L : Type v) (M : Type w) [LieRing L] [AddCommGroup M]
    [LieRingModule L M] :
    ∀ x y : L, ∀ m : M, ⁅⁅x, y⁆, m⁆ = ⁅x, ⁅y, m⁆⁆ - ⁅y, ⁅x, m⁆⁆ := by
  intro x y m
  rw [leibniz_lie x y m, add_sub_cancel_right]

/-- The bracket action of a `LieRingModule` is a Lie ring map into the additive endomorphisms
with the commutator bracket: there is an additive map `π : L → AddMonoid.End M` with
`π x m = ⁅x, m⁆` and `π ⁅x, y⁆ = π x * π y - π y * π x`, the product being composition.

Widths: as in `lie_lie_eq_commutator`; the target is the ring of additive endomorphisms of `M`,
with no scalars. Catalogue: rt-def-representation-lie-algebra. -/
theorem exists_addHom_lie_eq_commutator (L : Type v) (M : Type w) [LieRing L] [AddCommGroup M]
    [LieRingModule L M] :
    ∃ π : L →+ AddMonoid.End M, (∀ x m, π x m = ⁅x, m⁆) ∧
      ∀ x y, π ⁅x, y⁆ = π x * π y - π y * π x := by
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun m => ⁅x, m⁆) (lie_add x))
      (fun x y => AddMonoidHom.ext fun m => add_lie x y m), fun x m => rfl, fun x y => ?_⟩
  ext m
  exact lie_lie_eq_commutator L M x y m

end LieRepresentationAgreement
