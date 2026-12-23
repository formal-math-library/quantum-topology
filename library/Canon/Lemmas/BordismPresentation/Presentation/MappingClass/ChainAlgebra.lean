/-
Group algebra for the chain relation of a torus with two holes.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Group

/-!
# The chain relation from a lantern

Let `d`, `b`, `e`, `f` be elements of a group with `d`, `e`, `f` braiding `b` and `d` commuting
with `e`, let `c` commute with `d` and `b`, and let `e * f * c = D` with `D = Z * (d * d)` and `Z`
central among them, as for the lantern of a torus with two holes, `c` being its one-holed
boundary.  Then `f` is `e` moved by `b * (d * d) * b`, so `(d * b) ^ 6 * c⁻¹` commutes with `e`
and equals `(d * b * e) ^ 4 * Z⁻¹`.

## Main results

* `BordismPresentation.MappingClass.flip_eq_move`: the value of `f`.
* `BordismPresentation.MappingClass.half_sq_eq_defect`: the fourth power of the chain.
* `BordismPresentation.MappingClass.commute_chainDefect`: the defect commutes with `e`.
-/

namespace BordismPresentation.MappingClass

variable {G : Type*} [Group G] {d b e f c Z : G}

/-- The product there and back of a braiding pair commutes with the first. -/
theorem thereBack_mul (hd : d * b * d = b * d * b) :
    b * (d * d) * b * d = d * (b * (d * d) * b) :=
  calc b * (d * d) * b * d = b * d * (d * b * d) := by group
    _ = b * d * b * (d * b) := by rw [hd]; group
    _ = d * b * d * (d * b) := by rw [← hd]
    _ = d * (b * (d * d) * b) := by group

/-- The product there and back of a braiding pair commutes with the square of the first. -/
theorem commute_thereBack_sq (hd : d * b * d = b * d * b) :
    b * (d * d) * b * (d * d) = d * d * (b * (d * d) * b) := by
  have h := thereBack_mul hd
  calc b * (d * d) * b * (d * d) = b * (d * d) * b * d * d := (mul_assoc _ _ _).symm
    _ = d * (b * (d * d) * b) * d := by rw [h]
    _ = d * (b * (d * d) * b * d) := mul_assoc _ _ _
    _ = d * (d * (b * (d * d) * b)) := by rw [h]
    _ = d * d * (b * (d * d) * b) := (mul_assoc _ _ _).symm

/-- The product there and back of `d` and `b` and the element `e` satisfy the relation of braids
in an annulus. -/
theorem annular_braid (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b)
    (hde : Commute d e) :
    e * (b * (d * d) * b) * e * (b * (d * d) * b) =
      b * (d * d) * b * e * (b * (d * d) * b) * e := by
  have h : d * d * e = e * (d * d) := (hde.mul_left hde).eq
  calc e * (b * (d * d) * b) * e * (b * (d * d) * b)
      = e * b * (d * d) * (b * e * b) * (d * d) * b := by group
    _ = e * b * (d * d * e) * b * (e * (d * d)) * b := by rw [← he]; group
    _ = e * b * (e * (d * d)) * b * (d * d * e) * b := by
        rw [h]
    _ = e * b * e * ((d * d) * b * (d * d) * e * b) := by group
    _ = b * e * (b * (d * d) * b * (d * d)) * (e * b) := by rw [he]; group
    _ = b * (e * (d * d)) * (b * (d * d)) * (b * e * b) := by
        rw [commute_thereBack_sq hd]; group
    _ = b * (d * d) * e * b * (d * d * e) * (b * e) := by rw [← he, ← h]; group
    _ = b * (d * d) * (e * b * e) * (d * d) * b * e := by rw [h]; group
    _ = b * (d * d) * b * e * (b * (d * d) * b) * e := by rw [he]; group

/-- **The flip is `e` moved by the product there and back of `q` and `b`.** -/
theorem flip_eq_move {q : G} (he : e * b * e = b * e * b) (hf : f * b * f = b * f * b)
    (hqe : Commute q e) (hcb : Commute c b) (hZb : Commute Z b) (hZq : Commute Z q)
    (hl : e * f * c = Z * q) :
    f = b * q * b * e * (b * q * b)⁻¹ := by
  have hZ : Commute Z (q * b * q⁻¹) := (hZq.mul_right hZb).mul_right hZq.inv_right
  have h : e * f * b * (e * f)⁻¹ = q * b * q⁻¹ :=
    calc e * f * b * (e * f)⁻¹ = e * f * c * (c⁻¹ * b * c) * (e * f * c)⁻¹ := by group
      _ = Z * (q * b * q⁻¹) * Z⁻¹ := by
          rw [mul_assoc c⁻¹, ← hcb.eq, inv_mul_cancel_left, hl]; group
      _ = _ := by rw [hZ.eq, mul_inv_cancel_right]
  have h1 : f * b * f⁻¹ = b⁻¹ * f * b :=
    calc f * b * f⁻¹ = b⁻¹ * (b * f * b) * f⁻¹ := by group
      _ = b⁻¹ * f * b := by rw [← hf]; group
  have h2 : e⁻¹ * b * e = b * e * b⁻¹ :=
    calc e⁻¹ * b * e = e⁻¹ * (b * e * b) * b⁻¹ := by group
      _ = b * e * b⁻¹ := by rw [← he]; group
  calc f = b * (f * b * f⁻¹) * b⁻¹ := by rw [h1]; group
    _ = b * (e⁻¹ * (e * f * b * (e * f)⁻¹) * e) * b⁻¹ := by group
    _ = b * (e⁻¹ * q * b * (q⁻¹ * e)) * b⁻¹ := by rw [h]; group
    _ = b * q * (e⁻¹ * b * e) * q⁻¹ * b⁻¹ := by
        rw [hqe.inv_right.symm.eq, hqe.inv_left.eq]; group
    _ = _ := by rw [h2]; group

/-- The product there and back of the two tubes with the loop exchanges the tubes, and its
product with them keeps the loop. -/
theorem half_spec (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b) (hde : Commute d e) :
    b * (d * e) * b * (d * e) * b = b * (b * (d * e) * b * (d * e)) ∧
      b * (d * e) * b * d = e * (b * (d * e) * b) ∧
        b * (d * e) * b * e = d * (b * (d * e) * b) := by
  have h1 : b * (d * e) * b * d = e * (b * (d * e) * b) :=
    calc b * (d * e) * b * d = b * (e * d) * b * d := by rw [hde.eq]
      _ = b * e * (d * b * d) := by group
      _ = b * e * b * (d * b) := by rw [hd]; group
      _ = e * b * e * (d * b) := by rw [he]
      _ = e * (b * (e * d) * b) := by group
      _ = e * (b * (d * e) * b) := by rw [hde.eq]
  have h2 : b * (d * e) * b * e = d * (b * (d * e) * b) :=
    calc b * (d * e) * b * e = b * d * (e * b * e) := by group
      _ = b * d * b * (e * b) := by rw [he]; group
      _ = d * b * d * (e * b) := by rw [hd]
      _ = d * (b * (d * e) * b) := by group
  have h3 : b * (d * e) * b * (d * e) = d * e * (b * (d * e) * b) :=
    calc b * (d * e) * b * (d * e) = b * (d * e) * b * d * e := (mul_assoc _ _ _).symm
      _ = e * (b * (d * e) * b) * e := by rw [h1]
      _ = e * (b * (d * e) * b * e) := mul_assoc _ _ _
      _ = e * (d * (b * (d * e) * b)) := by rw [h2]
      _ = e * d * (b * (d * e) * b) := (mul_assoc _ _ _).symm
      _ = _ := by rw [hde.eq]
  refine ⟨?_, h1, h2⟩
  conv_rhs => rw [h3]
  group

/-- **The square of the half twist** of a torus: it is the product of the two halves of the
annular braid of `e` and the product there and back of `d` and `b`. -/
theorem half_sq_eq (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b) (hde : Commute d e) :
    b * (d * e) * b * (d * e) * (b * (d * e) * b * (d * e)) =
      b * (d * d) * b * (d * d) * (e * (b * (d * d) * b) * e) := by
  obtain ⟨hb, h1, h2⟩ := half_spec hd he hde
  set X := b * (d * e) * b * (d * e) with hX
  have hXd : X * d = e * X := by
    calc X * d = b * (d * e) * b * (d * (e * d)) := by rw [hX]; group
      _ = b * (d * e) * b * d * (d * e) := by rw [← hde.eq]; group
      _ = _ := by rw [h1, hX]; group
  have hXe : X * e = d * X := by
    calc X * e = b * (d * e) * b * ((d * e) * e) := by rw [hX]; group
      _ = b * (d * e) * b * e * (d * e) := by
          rw [(hde.symm.mul_right (Commute.refl e)).symm.eq]; group
      _ = _ := by rw [h2, hX]; group
  have hXb : Commute X b := hb
  have hX' : X = d * b * d * e * b * d := by
    calc X = b * (d * e) * b * d * e := by rw [hX]; group
      _ = e * (b * (d * e) * b * e) := by rw [h1]; group
      _ = e * d * b * (d * e) * b := by rw [h2]; group
      _ = d * e * b * (e * d) * b := by rw [← hde.eq]
      _ = d * (e * b * e) * d * b := by group
      _ = d * b * e * (b * d * b) := by rw [he]; group
      _ = d * b * (e * d) * b * d := by rw [← hd]; group
      _ = _ := by rw [← hde.eq]; group
  have hd2 : Commute (X * X) d := by
    show X * X * d = d * (X * X)
    rw [mul_assoc, hXd, ← mul_assoc, hXe, mul_assoc]
  have hb2 : Commute (X * X) b := hXb.mul_left hXb
  calc X * X = b * d * (X * X) * (b * d)⁻¹ := by rw [← (hb2.mul_right hd2).eq]; group
    _ = b * d * (d * b * d * e * (b * (d * d) * b * d) * e * b * d) * (b * d)⁻¹ := by
        rw [hX']; group
    _ = b * d * (d * b * d * e * (d * (b * (d * d) * b)) * e * b * d) * (b * d)⁻¹ := by
        rw [thereBack_mul hd]
    _ = b * (d * d) * b * (d * (e * d)) * (b * (d * d) * b) * e := by group
    _ = _ := by rw [← hde.eq]; group

/-- **The fourth power of the chain** is `Z` times the defect of the one-holed torus. -/
theorem half_sq_eq_defect (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b)
    (hf : f * b * f = b * f * b) (hde : Commute d e) (hcb : Commute c b)
    (hZb : Commute Z b) (hZd : Commute Z d) (hl : e * f * c = Z * (d * d)) :
    b * (d * e) * b * (d * e) * (b * (d * e) * b * (d * e)) = Z * ((d * b) ^ 6 * c⁻¹) := by
  have hm := flip_eq_move he hf (hde.mul_left hde) hcb hZb (hZd.mul_right hZd) hl
  have hZM : Commute Z (b * (d * d) * b) :=
    ((hZb.mul_right (hZd.mul_right hZd))).mul_right hZb
  have h3 : (d * b) ^ 3 = b * (d * d) * b * (d * d) := by
    calc (d * b) ^ 3 = d * b * d * (b * d * b) := by simp only [pow_three]; group
      _ = d * b * d * (d * b * d) := by rw [← hd]
      _ = d * (b * (d * d) * b) * d := by group
      _ = b * (d * d) * b * d * d := by rw [← thereBack_mul hd]
      _ = _ := mul_assoc _ _ _
  have hc : c⁻¹ = (d * d)⁻¹ * Z⁻¹ * (e * f) :=
    calc c⁻¹ = (e * f * c)⁻¹ * (e * f) := by group
      _ = _ := by rw [hl]; group
  have hp : (d * b) ^ 6 * c⁻¹ = Z⁻¹ * (b * (d * d) * b * (d * d) *
      (b * (d * d) * b) * (e * f)) := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, h3, hc]
    calc _ = b * (d * d) * b * (d * d) * (b * (d * d) * b) * Z⁻¹ * (e * f) := by group
      _ = _ := by
          rw [(((hZM.mul_right (hZd.mul_right hZd)).mul_right hZM).inv_left).symm.eq]; group
  rw [hp, mul_inv_cancel_left, half_sq_eq hd he hde, hm]
  generalize hM : b * (d * d) * b = M at *
  calc M * (d * d) * (e * M * e) = d * d * M * (e * M * e) := by
        rw [show M * (d * d) = d * d * M by subst hM; exact commute_thereBack_sq hd]
    _ = d * d * (M * e * M * e) := by group
    _ = d * d * (M * (e * M * e * M) * M⁻¹) := by group
    _ = d * d * (M * (M * e * M * e) * M⁻¹) := by
        rw [show e * M * e * M = M * e * M * e by subst hM; exact annular_braid hd he hde]
    _ = d * d * M * M * (e * (M * e * M⁻¹)) := by group
    _ = M * (d * d) * M * (e * (M * e * M⁻¹)) := by
        rw [show M * (d * d) = d * d * M by subst hM; exact commute_thereBack_sq hd]

/-- The defect of the one-holed torus commutes with `e`. -/
theorem commute_chainDefect (hd : d * b * d = b * d * b) (he : e * b * e = b * e * b)
    (hf : f * b * f = b * f * b) (hde : Commute d e) (hcb : Commute c b)
    (hZb : Commute Z b) (hZd : Commute Z d) (hZe : Commute Z e)
    (hl : e * f * c = Z * (d * d)) :
    Commute ((d * b) ^ 6 * c⁻¹) e := by
  obtain ⟨-, h1, h2⟩ := half_spec hd he hde
  have hXe : b * (d * e) * b * (d * e) * e = d * (b * (d * e) * b * (d * e)) := by
    calc _ = b * (d * e) * b * ((d * e) * e) := by group
      _ = b * (d * e) * b * e * (d * e) := by
          rw [(hde.symm.mul_right (Commute.refl e)).symm.eq]; group
      _ = _ := by rw [h2]; group
  have hXd : b * (d * e) * b * (d * e) * d = e * (b * (d * e) * b * (d * e)) := by
    calc _ = b * (d * e) * b * (d * (e * d)) := by group
      _ = b * (d * e) * b * d * (d * e) := by rw [← hde.eq]; group
      _ = _ := by rw [h1]; group
  have h : Commute (b * (d * e) * b * (d * e) * (b * (d * e) * b * (d * e))) e := by
    show _ * e = e * _
    rw [mul_assoc, hXe, ← mul_assoc, hXd, mul_assoc]
  rw [half_sq_eq_defect hd he hf hde hcb hZb hZd hl] at h
  have := hZe.inv_left.mul_left h
  rwa [inv_mul_cancel_left] at this

end BordismPresentation.MappingClass
