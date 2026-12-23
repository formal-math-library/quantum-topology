import Canon.Algebra.QuadraticForm.GaussSum

universe u v

namespace QuadraticFunction

variable {G : Type u} {A : Type v} [AddCommGroup G] [AddCommGroup A]

/-- The polar `b(x, y) = q(x + y) - q(x) - q(y)` of a quadratic function is symmetric, additive in
the left variable and additive in the right variable.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, footnote 37.
Catalogue: qt-def-quadratic-function. -/
theorem polar_symm_and_additive (q : QuadraticFunction G A) :
    (∀ x y, q (x + y) - q x - q y = q (y + x) - q y - q x) ∧
    (∀ x y z, q (x + y + z) - q (x + y) - q z =
      (q (x + z) - q x - q z) + (q (y + z) - q y - q z)) ∧
    (∀ x y z, q (x + (y + z)) - q x - q (y + z) =
      (q (x + y) - q x - q y) + (q (x + z) - q x - q z)) := by
  have hs : ∀ x y, q (x + y) - q x - q y = q (y + x) - q y - q x := fun x y => by
    rw [add_comm y x, sub_right_comm]
  have hl : ∀ x y z, q (x + y + z) - q (x + y) - q z =
      (q (x + z) - q x - q z) + (q (y + z) - q y - q z) := q.polar_add_left
  refine ⟨hs, hl, fun x y z => ?_⟩
  rw [hs x (y + z), hl y z x, hs y x, hs z x]

/-- For every quadratic function `q : G → A` there is a symmetric ℤ-bilinear map
`B : G →ₗ[ℤ] G →ₗ[ℤ] A` with `B x y = q(x + y) - q(x) - q(y)`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, footnote 37.
Catalogue: qt-def-quadratic-function. -/
theorem exists_bilin_polar_d9 (q : QuadraticFunction G A) :
    ∃ B : G →ₗ[ℤ] G →ₗ[ℤ] A, (∀ x y, B x y = B y x) ∧
      ∀ x y, B x y = q (x + y) - q x - q y := by
  obtain ⟨hs, hl, hr⟩ := q.polar_symm_and_additive
  let B : G →ₗ[ℤ] G →ₗ[ℤ] A := LinearMap.mk₂ ℤ (fun x y => q (x + y) - q x - q y) hl
    (fun c m n => (AddMonoidHom.mk' (fun x => q (x + n) - q x - q n)
      fun a b => hl a b n).map_zsmul c m)
    hr
    (fun c m n => (AddMonoidHom.mk' (fun y => q (m + y) - q m - q y)
      fun a b => hr m a b).map_zsmul c n)
  exact ⟨B, fun x y => hs x y, fun _ _ => rfl⟩

end QuadraticFunction
