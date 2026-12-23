import Canon.Bridge.Proofs.Stendhal.GeneralRelabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Tower

/-!
# The tower of `T^lam` seen by finitely many colours

A finite family of colours, given by an embedding `f : J ↪ I` into an arbitrary set of colours,
acts on the product of all the algebras `T^lam(ν)` over `I` as a tower over `J`. Its lattice is
`(J → ℤ) × (J → ℤ)`: the values of the coroots of `J` and the coefficients of their roots.

## Main definitions

* `Canon.Stendhal.Components.coordDatum`: the root datum on `(J → ℤ) × (J → ℤ)`.
* `Canon.Stendhal.Components.colourTower`: the tower.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v w

open scoped Classical

variable {I : Type u} {J : Type w} {D : CartanDatum I} {k : Type v} [CommRing k]
  (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (f : J ↪ I)

/-- The root of `v` has the coordinates `(a(-, v), δ_v)`; the coroot of `u` reads off the first
coordinate at `u`. -/
def coordDatum (D : CartanDatum I) (f : J ↪ I) :
    RootDatum (D.comap f) ((J → ℤ) × (J → ℤ)) where
  root v := (fun u => D.a (f u) (f v), Pi.single v 1)
  coroot u := (LinearMap.proj u).comp (LinearMap.fst ℤ (J → ℤ) (J → ℤ))
  coroot_root _ _ := rfl

/-- The coordinates of a block: the values of the coroots at its weight and its coefficients on
the colours of `J`. -/
def coordWeight (D : CartanDatum I) (lam : Fin ℓ → I → ℕ) (f : J ↪ I) (y : I →₀ ℤ) :
    (J → ℤ) × (J → ℤ) :=
  (fun u => ∑ m, (lam m (f u) : ℤ) + y.sum fun b c => c * D.a (f u) b, fun u => y (f u))

/-- Removing a strand adds the root to the coordinates. -/
lemma coordWeight_add_single (y : I →₀ ℤ) (v : J) :
    coordWeight D lam f (y + Finsupp.single (f v) 1) =
      coordWeight D lam f y + (coordDatum D f).root v := by
  refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
  · show (∑ m, (lam m (f u) : ℤ)) + (y + Finsupp.single (f v) (1 : ℤ)).sum
        (fun b (c : ℤ) => c * D.a (f u) b) =
      (∑ m, (lam m (f u) : ℤ)) + y.sum (fun b (c : ℤ) => c * D.a (f u) b) + D.a (f u) (f v)
    rw [Finsupp.sum_add_index' (h := fun b (c : ℤ) => c * D.a (f u) b) (fun b => zero_mul _)
      (fun b c c' => add_mul c c' _),
      Finsupp.sum_single_index (h := fun b (c : ℤ) => c * D.a (f u) b) (zero_mul _), one_mul,
      add_assoc]
  · show ((y + Finsupp.single (f v) 1 : I →₀ ℤ)) (f u) = y (f u) + Pi.single (M := fun _ => ℤ) v 1 u
    rw [Finsupp.add_apply, Finsupp.single_apply, Pi.single_apply]
    simp [f.injective.eq_iff, eq_comm]

variable [Fintype J]

/-- The product of the algebras `T^lam(ν)` as a tower over the colours of `J`. -/
def colourTower : TwoKacMoody.Tower k (Components P lam) (coordDatum D f).toGeneralized
    (P.comap f).Q (I →₀ ℤ) where
  shift u := shift P lam (f u)
  dot u := dot P lam (f u)
  cross u v := cross P lam (f u) (f v)
  block y ν := if contentBlock ν = y then 1 else 0
  weight := coordWeight D lam f
  up u := Equiv.addRight (Finsupp.single (f u) 1)
  weight_up u y := coordWeight_add_single lam f y u
  block_comm x b := funext fun ν => by
    rw [Pi.mul_apply, Pi.mul_apply]
    split_ifs <;> simp
  shift_block u x := by
    refine ext_shift (i := f u) (fun μ hμ => ?_) fun ν => ?_
    · simp [shift_apply_eq_zero hμ]
    rw [Pi.mul_apply, shift_apply_add, shift_apply_add, Pi.one_apply,
      ← contentBlock_add_single ν (f u)]
    simp only [Equiv.coe_addRight, add_left_inj]
    split_ifs <;> simp
  dot_comm u := dot_comm (f u)
  shift_one_mul_dot u := by
    rw [shift_one_eq_tail, dot, ← mul_assoc, ← (commute_lastDot_tail 1 [f u]).eq, mul_assoc,
      tail_mul_self]
  cross_comm u v := cross_comm (f u) (f v)
  shift_one_mul_cross u v := by
    rw [shift_one_eq_tail, shift_tail, cross]
    exact tail_mul_lastCross_pair (f u) (f v) ⟨[], rfl⟩
  nilHecke_left u := nilHecke_left (f u)
  nilHecke_right u := nilHecke_right (f u)
  dotSlide_left _ _ h := dotSlide_left (f.injective.ne h)
  dotSlide_right _ _ h := dotSlide_right (f.injective.ne h)
  cross_square u v := cross_square (f u) (f v)
  braid _ _ _ h := braid fun e => congrArg f (h (f.injective e))
  braid_difference u v _ := braid_difference (f u) (f v)

end Canon.Stendhal.Components

end
