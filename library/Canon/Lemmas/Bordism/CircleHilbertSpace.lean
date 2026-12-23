/-
The bilinear form and the involution of the Hilbert space of the circle.
-/
import Canon.Bordism.CircleForm
import Canon.Lemmas.Bordism.SurfaceTheory

/-!
# The form and the involution of the Hilbert space of the circle

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle` its
Hilbert space of the circle.

## Main results

* `circleForm_symm`, `circleForm_circleStar`: the form `(·, ·)` on `H` is symmetric, and
  `(x, y*) = ⟨x, y⟩`.
* `circleStar_circleStar`, `circleStar_add`, `circleStar_smul`, `inner_circleStar_circleStar`:
  `x ↦ x*` is a conjugate-linear anti-unitary involution.
* `circleForm_eq_pairing_U`: the form does not depend on the diffeomorphism used to identify the
  circle with the opposite orientation with the circle.
* `pairing_eq_circleForm`, `circleStar_U`: the forms and the maps `y ↦ y*` of all circles
  descend to the form and the involution of `H`.
* `circleIdent_eq`, `circleIdent_U`: the identification of the space of a circle with `H` is the
  map of every orientation-preserving diffeomorphism to the standard circle, and it turns the
  maps of the diffeomorphisms between circles into the identity of `H`.
-/

open scoped Manifold ContDiff ComplexConjugate

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

theorem circleForm_apply (x y : T.H circle) :
    T.circleForm x y = T.pairing circle x (T.U circleInv preserves_circleInv y) :=
  rfl

/-- `(x, y*) = ⟨x, y⟩`, the inner product being linear in `x`. -/
theorem circleForm_circleStar (x y : T.H circle) :
    T.circleForm x (T.circleStar y) = inner ℂ y x := by
  rw [circleForm_apply, circleStar, LinearIsometryEquiv.apply_symm_apply, T.pairing_star]

/-- The form of the Hilbert space of the circle is symmetric. -/
theorem circleForm_symm (x y : T.H circle) : T.circleForm x y = T.circleForm y x := by
  rw [circleForm_apply, circleForm_apply, T.pairing_symm circle x,
    ← T.pairing_U circleInv preserves_circleInv y (T.U circleInv preserves_circleInv x)]
  have h := T.U_trans (M := circle) (N := circle.reverse) (P := circle.reverse.reverse) circleInv
    preserves_circleInv circleInv (preserves_reverse preserves_circleInv) x
  exact congrArg _ ((T.U_eq_of_circle _ _ _ _ x).trans h)

/-- The form does not depend on the identification of the circle with the opposite orientation
with the circle: every orientation-preserving diffeomorphism `g` from the circle to its reverse
gives the form `(x, y) = (x, U_g y)_Σ`. -/
theorem circleForm_eq_pairing_U (g : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.reverse.carrier)
    (hg : circle.orientation.Preserves circle.reverse.orientation g) (x y : T.H circle) :
    T.circleForm x y = T.pairing circle x (T.U g hg y) := by
  rw [circleForm_apply, T.U_eq_of_circle circleInv g preserves_circleInv hg]

/-- The form of the Hilbert space of the circle is non-degenerate. -/
theorem circleForm_left_injective (x : T.H circle) (h : ∀ y, T.circleForm x y = 0) : x = 0 := by
  refine T.pairing_left_injective circle x fun y => ?_
  obtain ⟨z, rfl⟩ := (T.U circleInv preserves_circleInv).surjective y
  exact h z

/-- The involution is additive. -/
theorem circleStar_add (x y : T.H circle) :
    T.circleStar (x + y) = T.circleStar x + T.circleStar y := by
  simp only [circleStar, T.star_add, map_add]

/-- The involution is conjugate-linear. -/
theorem circleStar_smul (c : ℂ) (x : T.H circle) :
    T.circleStar (c • x) = conj c • T.circleStar x := by
  simp only [circleStar, T.star_smul, map_smul]

/-- The involution is anti-unitary: `⟨x*, y*⟩ = ⟨y, x⟩`. -/
theorem inner_circleStar_circleStar (x y : T.H circle) :
    inner ℂ (T.circleStar x) (T.circleStar y) = inner ℂ y x := by
  rw [circleStar, circleStar, LinearIsometryEquiv.inner_map_map, T.inner_star_star]

/-- `x** = x`. -/
theorem circleStar_circleStar (x : T.H circle) : T.circleStar (T.circleStar x) = x := by
  rw [circleStar, circleStar, T.U_symm, T.U_symm, T.star_U, T.star_star]
  have h₁ := T.U_trans (M := circle) (N := circle.reverse.reverse) (P := circle.reverse)
    (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (preserves_refl_reverse_reverse circle)
    circleInv.symm (preserves_reverse (preserves_symm circleInv preserves_circleInv)) x
  have h₂ := T.U_trans (M := circle) (N := circle.reverse) (P := circle) _
    (preserves_trans (preserves_refl_reverse_reverse circle)
      (preserves_reverse (preserves_symm circleInv preserves_circleInv)))
    circleInv.symm (preserves_symm circleInv preserves_circleInv) x
  exact ((congrArg _ h₁.symm).trans h₂.symm).trans (T.U_circle _ _ x)

/-- **The forms of all circles descend to the form of `H`.**  For a circle `Σ`, identified with
the standard circle by `f` and, with the opposite orientation, by `g`, the form `(x, y)_Σ` is
the form of `H` at `U_f x` and `U_g y`. -/
theorem pairing_eq_circleForm {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : M.orientation.Preserves circle.orientation f)
    (g : M.reverse.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hg : M.reverse.orientation.Preserves circle.orientation g) (x : T.H M)
    (y : T.H M.reverse) : T.pairing M x y = T.circleForm (T.U f hf x) (T.U g hg y) := by
  have : ConnectedSpace M.reverse.carrier := ‹ConnectedSpace M.carrier›
  rw [circleForm_apply, ← T.U_trans, ← T.pairing_U f hf x y]
  exact congrArg _ (T.U_eq_of_connected _ _ _ _ y)

/-- **The maps `y ↦ y*` of all circles descend to the involution of `H`.** -/
theorem circleStar_U {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : M.orientation.Preserves circle.orientation f)
    (g : M.reverse.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hg : M.reverse.orientation.Preserves circle.orientation g) (x : T.H M) :
    T.circleStar (T.U f hf x) = T.U g hg (T.star M x) := by
  have : ConnectedSpace M.reverse.carrier := ‹ConnectedSpace M.carrier›
  rw [circleStar, T.star_U, T.U_symm]
  have h := T.U_trans (M := M.reverse) (N := circle.reverse) (P := circle) f
    (preserves_reverse hf) circleInv.symm (preserves_symm circleInv preserves_circleInv)
    (T.star M x)
  exact h.symm.trans (T.U_eq_of_connected _ _ _ _ _)

/-- **The identification of the space of a circle with `H` is canonical**: it is the map of
every orientation-preserving diffeomorphism from the circle to the standard circle. -/
theorem circleIdent_eq {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : M.orientation.Preserves circle.orientation f) (x : T.H M) :
    T.circleIdent M x = T.U f hf x := by
  exact T.U_eq_of_connected _ _ _ _ x

/-- With the spaces of the circles identified with `H`, the map of an orientation-preserving
diffeomorphism between two circles is the identity of `H`. -/
theorem circleIdent_U {M N : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : T.H M) :
    T.circleIdent N (T.U f hf x) = T.circleIdent M x := by
  obtain ⟨g, hg⟩ := exists_diffeomorph_circle N
  rw [T.circleIdent_eq g hg, ← T.U_trans, ← T.circleIdent_eq (f.trans g) (preserves_trans hf hg)]

/-- The form of a circle is the form of `H` on the vectors identified with vectors of `H`. -/
theorem pairing_eq_circleForm_circleIdent {M : ClosedOrientedManifold 1}
    [ConnectedSpace M.carrier] (x : T.H M) (y : T.H M.reverse) :
    T.pairing M x y = T.circleForm (T.circleIdent M x) (T.circleIdent M.reverse y) := by
  obtain ⟨f, hf⟩ := exists_diffeomorph_circle M
  obtain ⟨g, hg⟩ := exists_diffeomorph_circle M.reverse
  rw [T.circleIdent_eq f hf, T.circleIdent_eq g hg]
  exact T.pairing_eq_circleForm f hf g hg x y

/-- The map `y ↦ y*` of a circle is the involution of `H` on the vectors identified with vectors
of `H`. -/
theorem circleStar_circleIdent {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (x : T.H M) : T.circleStar (T.circleIdent M x) = T.circleIdent M.reverse (T.star M x) := by
  obtain ⟨f, hf⟩ := exists_diffeomorph_circle M
  obtain ⟨g, hg⟩ := exists_diffeomorph_circle M.reverse
  rw [T.circleIdent_eq f hf, T.circleIdent_eq g hg]
  exact T.circleStar_U f hf g hg x

end UnitarySurfaceTheory

end BordismB
