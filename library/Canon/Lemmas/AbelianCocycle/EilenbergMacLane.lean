/-
The diagonal of abelian 3-cocycles and quadratic forms.
-/
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.AbelianCocycle.Lift
import Canon.Lemmas.AbelianCocycle.Trivial
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The theorem of Eilenberg and Mac Lane on abelian 3-cocycles

For an abelian group `A` and a divisible group of values `M`, `(ω, c) ↦ (a ↦ c (a, a))` is a
surjection of abelian 3-cocycles onto quadratic forms whose kernel is the group of abelian
coboundaries.

* `IsAbelianMulCocycle₃.diag_quadratic`: the diagonal is a quadratic form.
* `exists_coboundary_iff_diag_eq_one`: its kernel.
* `exists_mulEquiv_diag`: the induced isomorphism, for any subgroup of coboundaries and any
  subgroup of quadratic forms with these membership conditions.
-/

namespace groupCohomology

variable {A M : Type*} [CommGroup A] [CommGroup M]

/-- The diagonal of an abelian 3-cocycle satisfies the two laws of a quadratic form. -/
theorem IsAbelianMulCocycle₃.diag_quadratic {ω : A → A → A → M} {c : A → A → M}
    (h : IsAbelianMulCocycle₃ ω c) :
    (∀ a, c a⁻¹ a⁻¹ = c a a) ∧ ∀ a b d, c (a * b * d) (a * b * d) /
      (c (a * b) (a * b) * c d d) =
        c (a * d) (a * d) / (c a a * c d d) * (c (b * d) (b * d) / (c b b * c d d)) := by
  refine ⟨h.quad_inv, fun a b d => ?_⟩
  have hq : ∀ x y, c (x * y) (x * y) / (c x x * c y y) = c x y * c y x := fun x y => by
    rw [h.quad_mul, mul_assoc (c x y * c y x), mul_div_assoc, div_self', mul_one]
  rw [hq, hq, hq, h.pairing_mul_left]

/-- An abelian 3-cocycle is a coboundary exactly when its diagonal is trivial. -/
theorem exists_coboundary_iff_diag_eq_one {ω : A → A → A → M} {c : A → A → M}
    (h : IsAbelianMulCocycle₃ ω c) :
    (∃ κ : A → A → M,
        (∀ a b d, ω a b d = κ b d * (κ (a * b) d)⁻¹ * κ a (b * d) * (κ a b)⁻¹) ∧
        ∀ a b, c a b = κ b a * (κ a b)⁻¹) ↔ ∀ a, c a a = 1 :=
  ⟨fun ⟨κ, _, hc⟩ a => by rw [hc, mul_inv_cancel], h.exists_coboundary_of_diag_eq_one⟩

/-- The diagonal induces an isomorphism from the cocycles modulo those with trivial diagonal onto
the quadratic forms. -/
theorem exists_mulEquiv_diag (hdiv : ∀ (x : M) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)
    (B : Subgroup (mulAbelianCocycles₃ A M)) (hB : ∀ ζ, ζ ∈ B ↔ ∀ a, ζ.1.2 a a = 1)
    (Q : Subgroup (A → M))
    (hQ : ∀ q, q ∈ Q ↔ (∀ a, q a⁻¹ = q a) ∧ ∀ a b d, q (a * b * d) / (q (a * b) * q d) =
      q (a * d) / (q a * q d) * (q (b * d) / (q b * q d))) :
    ∃ f : mulAbelianCocycles₃ A M ⧸ B ≃* Q,
      ∀ ζ a, (f (QuotientGroup.mk ζ)).1 a = ζ.1.2 a a := by
  let g : mulAbelianCocycles₃ A M →* Q :=
    { toFun := fun ζ => ⟨fun a => ζ.1.2 a a, (hQ _).2 ζ.2.diag_quadratic⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : g.ker = B := Subgroup.ext fun ζ => by
    rw [MonoidHom.mem_ker, hB, Subtype.ext_iff, funext_iff]
    rfl
  have hsurj : Function.Surjective g := fun q => by
    obtain ⟨ω, c, h, hc⟩ := exists_isAbelianMulCocycle₃_diag_eq hdiv q.1 ((hQ _).1 q.2).1
      ((hQ _).1 q.2).2
    exact ⟨⟨(ω, c), h⟩, Subtype.ext (funext hc)⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective g hsurj), fun _ _ => rfl⟩

end groupCohomology
