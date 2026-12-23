import Canon.Algebra.QuadraticForm.GaussSum

namespace QuadraticFunction

variable {G : Type*} {A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- The polar `(x, y) ↦ q(x + y) - q(x) - q(y)` of a quadratic function
`q : QuadraticFunction G A` is symmetric and additive in each variable: additivity in the first
variable is the stored field `polar_add_left`, symmetry is `add_comm` in `G`, and additivity in
the second variable follows from the two.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, footnote 37.
Catalogue: qt-def-quadratic-function. -/
theorem polar_symm_add (q : QuadraticFunction G A) :
    (∀ x y, q (x + y) - q x - q y = q (y + x) - q y - q x) ∧
    (∀ x y z, q (x + y + z) - q (x + y) - q z =
      (q (x + z) - q x - q z) + (q (y + z) - q y - q z)) ∧
    (∀ x y z, q (x + (y + z)) - q x - q (y + z) =
      (q (x + y) - q x - q y) + (q (x + z) - q x - q z)) := by
  have hl : ∀ x y z, q (x + y + z) - q (x + y) - q z =
      (q (x + z) - q x - q z) + (q (y + z) - q y - q z) := q.polar_add_left
  have hs : ∀ x y, q (x + y) - q x - q y = q (y + x) - q y - q x := fun x y => by
    rw [add_comm x y, sub_sub, sub_sub, add_comm (q x) (q y)]
  refine ⟨hs, hl, fun x y z => ?_⟩
  rw [hs x (y + z), hs x y, hs x z]
  exact hl y z x

/-- For a quadratic function `q : QuadraticFunction G A` there is a symmetric `ℤ`-bilinear map
`B : G →ₗ[ℤ] G →ₗ[ℤ] A` with `B x y = q(x + y) - q(x) - q(y)`: the polar of `q` is bilinear, as
the source's definition asks, though only its additivity in the first variable is stored.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, footnote 37.
Catalogue: qt-def-quadratic-function. -/
theorem exists_bilin_polar_d4 (q : QuadraticFunction G A) :
    ∃ B : G →ₗ[ℤ] G →ₗ[ℤ] A, (∀ x y, B x y = B y x) ∧
      ∀ x y, B x y = q (x + y) - q x - q y := by
  obtain ⟨hs, hl, hr⟩ := q.polar_symm_add
  let inner : G → G →ₗ[ℤ] A := fun x =>
    (AddMonoidHom.mk' (fun y => q (x + y) - q x - q y) fun y z => hr x y z).toIntLinearMap
  let B : G →ₗ[ℤ] G →ₗ[ℤ] A :=
    (AddMonoidHom.mk' inner fun x y => LinearMap.ext fun z => hl x y z).toIntLinearMap
  exact ⟨B, fun x y => hs x y, fun _ _ => rfl⟩

end QuadraticFunction
