import Canon.Lemmas.FurtherNotions.ArfInvariant
import Canon.FurtherNotions.Agreement.ArfInvariant
import Canon.QuadraticForm.Arf.Sanity

/-!
# Tests for the Arf invariant by symplectic bases

The definition agrees with `QuadraticForm.arfInvariant` on finite spaces. So every form on a finite
space has exactly one Arf invariant, and it is computed by counting zeros. The other tests are
values on small forms and the properties that the source lists: the formula over a symplectic basis,
the value of the forms that are not proper, additivity and the classification.
-/

namespace FurtherNotions.ArfInvariantSanity

open QuadraticMap QuadraticForm

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- **The two definitions of the Arf invariant agree**: the one value that a symplectic basis of the
quotient by the radical gives is the one that the majority of the values of the form gives. -/
theorem isArfInvariant_iff_eq_arfInvariant [Fintype V] (Q : QuadraticForm (ZMod 2) V)
    (r : WithTop (ZMod 2)) : IsArfInvariant Q r ↔ r = arfInvariant Q :=
  isArfInvariant_iff

/-- Every quadratic form on a finite space has exactly one Arf invariant. -/
theorem existsUnique_isArfInvariant [Finite V] (Q : QuadraticForm (ZMod 2) V) :
    ∃! r, IsArfInvariant Q r := by
  have := Fintype.ofFinite V
  exact ⟨arfInvariant Q, isArfInvariant_iff.2 rfl, fun _ => isArfInvariant_iff.1⟩

/-- The Arf invariant of a form that takes the value `0` more often than the value `1` is `0`. -/
theorem isArfInvariant_zero_iff [Fintype V] (Q : QuadraticForm (ZMod 2) V) :
    IsArfInvariant Q (0 : ZMod 2) ↔
      (Finset.univ.filter fun v => Q v = 1).card < (Finset.univ.filter fun v => Q v = 0).card := by
  rw [isArfInvariant_iff, arfInvariant]
  split_ifs <;> simp_all

/-! ### Values -/

/-- The Arf invariant of the hyperbolic plane `x y` is `0`. -/
theorem isArfInvariant_hyperbolicPlane (r : WithTop (ZMod 2)) :
    IsArfInvariant
      (Matrix.toQuadraticForm' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))) r ↔
      r = (0 : ZMod 2) := by
  rw [isArfInvariant_iff, ArfSanity.arfInvariant_hyperbolicPlane]

/-- The Arf invariant of the plane `x² + x y + y²` is `1`. -/
theorem isArfInvariant_anisotropicPlane (r : WithTop (ZMod 2)) :
    IsArfInvariant
      (Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2))) r ↔
      r = (1 : ZMod 2) := by
  rw [isArfInvariant_iff, ArfSanity.arfInvariant_anisotropicPlane]

/-- The form `x y + y²` is a hyperbolic plane in the coordinates `x + y` and `y`, so its Arf
invariant is `0`, although it has the value `1` on one vector of the standard basis. -/
theorem isArfInvariant_mul_add_sq (r : WithTop (ZMod 2)) :
    IsArfInvariant
      (Matrix.toQuadraticForm' (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2))) r ↔
      r = (0 : ZMod 2) := by
  rw [isArfInvariant_iff]
  exact Eq.congr_right (by decide)

/-- The form `x²` on a line is not proper, and its Arf invariant is `∞`. -/
theorem isArfInvariant_sq (r : WithTop (ZMod 2)) :
    IsArfInvariant (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) r ↔ r = ⊤ := by
  rw [isArfInvariant_iff, ArfSanity.arfInvariant_sq]

/-! ### Properties -/

/-- The forms with Arf invariant `∞` are those that are not proper: some vector of the radical of
the polar form has value `1`. -/
theorem isArfInvariant_top_iff [Finite V] (Q : QuadraticForm (ZMod 2) V) :
    IsArfInvariant Q ⊤ ↔ ∃ x, (∀ y, polar Q x y = 0) ∧ Q x = 1 := by
  have := Fintype.ofFinite V
  rw [isArfInvariant_iff, eq_comm, ArfSanity.arfInvariant_eq_top_iff]

/-- The Arf invariant of a form on a space with a symplectic basis `a i`, `b i` is the sum of the
products `Q (a i) * Q (b i)`. -/
theorem isArfInvariant_iff_of_isSymplecticBasis [Finite V] {n : ℕ} (Q : QuadraticForm (ZMod 2) V)
    (B : Module.Basis (Fin n ⊕ Fin n) (ZMod 2) V)
    (hB : LinearMap.BilinForm.IsSymplecticBasis Q.polarBilin B) (r : WithTop (ZMod 2)) :
    IsArfInvariant Q r ↔ r = (∑ i, Q (B (Sum.inl i)) * Q (B (Sum.inr i)) : ZMod 2) := by
  have := Fintype.ofFinite V
  rw [isArfInvariant_iff, ArfSanity.arfInvariant_of_symplecticBasis Q B
    (fun i j => by simpa using hB (.inl i) (.inl j))
    (fun i j => by simpa using hB (.inr i) (.inr j))
    (fun i j => by simpa [Matrix.one_apply] using hB (.inl i) (.inr j))]

/-- The Arf invariant is additive for orthogonal sums, and a sum with a form that is not proper is
not proper. -/
theorem IsArfInvariant.prod [Finite V] [Finite W] {Q : QuadraticForm (ZMod 2) V}
    {Q' : QuadraticForm (ZMod 2) W} {r r' : WithTop (ZMod 2)} (h : IsArfInvariant Q r)
    (h' : IsArfInvariant Q' r') : IsArfInvariant (Q.prod Q') (r + r') := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  rw [isArfInvariant_iff] at h h' ⊢
  rw [h, h', ArfSanity.arfInvariant_prod]

/-- **Classification.** Two forms on finite spaces are isometric exactly when the spaces have the
same dimension, the radicals of the polar forms have the same dimension, and the Arf invariants
agree. -/
theorem nonempty_isometryEquiv_iff [Finite V] [Finite W] (Q : QuadraticForm (ZMod 2) V)
    (Q' : QuadraticForm (ZMod 2) W) :
    Nonempty (QuadraticMap.IsometryEquiv Q Q') ↔
      Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W ∧
      Module.finrank (ZMod 2) (LinearMap.ker Q.polarBilin) =
        Module.finrank (ZMod 2) (LinearMap.ker Q'.polarBilin) ∧
      ∃ r, IsArfInvariant Q r ∧ IsArfInvariant Q' r := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  simp [ArfSanity.nonempty_isometryEquiv_iff, isArfInvariant_iff]

end FurtherNotions.ArfInvariantSanity
