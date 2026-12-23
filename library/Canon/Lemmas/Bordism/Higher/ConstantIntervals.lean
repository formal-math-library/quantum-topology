import Canon.Bordism.Higher.Interval

/-!
# Constant intervals

Closed intervals with given end points form a family over every extended simplex that does not
depend on the parameters.

## Main definitions

* `HigherBord.IntSimplex.constant`: the constant family.
-/

namespace HigherBord.IntSimplex

variable {k k' l m : ℕ} {p q : Fin (k + 1) → ℝ}

/-- The intervals `[p j, q j]`, for all parameters. -/
def constant (p q : Fin (k + 1) → ℝ) (h : ∀ j, p j < q j) (hp : Monotone p) (hq : Monotone q) :
    IntSimplex k l where
  a j _ := p j
  b j _ := q j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := h j
  a_mono _ _ hij _ := hp hij
  b_mono _ _ hij _ := hq hij

variable (h : ∀ j, p j < q j) (hp : Monotone p) (hq : Monotone q)

/-- Restricting the parameters changes nothing. -/
theorem constant_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (constant p q h hp hq : IntSimplex k l).spatial f = constant p q h hp hq :=
  rfl

/-- Selected intervals of a constant family are constant. -/
theorem constant_reindex (g : Fin (k' + 1) →o Fin (k + 1)) :
    (constant p q h hp hq : IntSimplex k l).reindex g =
      constant (p ∘ g) (q ∘ g) (fun j => h (g j)) (hp.comp g.monotone) (hq.comp g.monotone) :=
  rfl

end HigherBord.IntSimplex
