/-
The A-polynomial of the group of the figure-eight knot in its Artin presentation.
-/
import Canon.APolynomial
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.Braid.FigureEightLongitude

/-!
# The A-polynomial of the figure-eight knot group in the Artin presentation

The figure-eight knot is the closed braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, and the
Artin presentation of its group has the generators `x₀, x₁, x₂` and the relators `x_k⁻¹ * w(x_k)`,
where `w(x₀) = x₀ x₂ x₀⁻¹ x₂⁻¹ x₁ x₂ x₀ x₂⁻¹ x₀⁻¹`, `w(x₁) = x₀ x₂ x₀⁻¹` and
`w(x₂) = x₂⁻¹ x₁⁻¹ x₂ x₀ x₂⁻¹ x₁ x₂`.  This file computes the eigenvalue set of this group for the
meridian `x₀` and the longitude `Braid.figureEightLongitude`, each of them up to inversion, and
shows that `(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)` is an A-polynomial.

The computation is carried over from the group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` of
`FigureEightPresentation`, whose eigenvalue pairs for the meridian `a` and the longitude
`b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹` are known, along two homomorphisms:

* `APolynomial.FigureEightArtin.ofTwoGenerator`, which maps `a` to `x₀` and the longitude to the
  inverse of `Braid.figureEightLongitude`: it is `a ↦ x₂`, `b ↦ x₀` followed by the conjugation
  by `x₂⁻¹ x₀ x₂ x₀⁻¹`;
* `APolynomial.FigureEightArtin.toTwoGenerator`, which maps `x₀` to `a` and
  `Braid.figureEightLongitude` to the inverse of the longitude: it is `x₀ ↦ b`, `x₁ ↦ b a b⁻¹`,
  `x₂ ↦ a` followed by the conjugation by `(a⁻¹ b a b⁻¹)⁻¹`.

The four choices of signs give the same eigenvalue set, because the curve of the figure-eight knot
is invariant under `l ↦ l⁻¹` and under `m ↦ m⁻¹`.

## Main results

* `APolynomial.eigenvalueSet_figureEight_artin`: the eigenvalue set.
* `APolynomial.isAPolynomial_figureEight_artin`: the A-polynomial.
-/

open Matrix MvPolynomial

namespace APolynomial

namespace FigureEightArtin

open Braid FigureEightPresentation SL2Triangular

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` acts on the free group on `x₀, x₁, x₂` by four Artin
endomorphisms. -/
theorem artinWordEquiv_figureEightWord (g : FreeGroup (Fin 3)) :
    artinWordEquiv figureEightWord g =
      FreeGroup.artinInvHom (1 : Fin 3) 2 (FreeGroup.artinHom (0 : Fin 3) 1
        (FreeGroup.artinInvHom (1 : Fin 3) 2 (FreeGroup.artinHom (0 : Fin 3) 1 g))) :=
  rfl

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` maps `x₀` to `x₀ x₂ x₀⁻¹ x₂⁻¹ x₁ x₂ x₀ x₂⁻¹ x₀⁻¹`. -/
theorem artinWordEquiv_of_zero :
    artinWordEquiv figureEightWord (FreeGroup.of (0 : Fin 3)) =
      FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 *
        FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [artinWordEquiv_figureEightWord]
  simp only [map_mul, map_inv, FreeGroup.artinHom_of_left,
    FreeGroup.artinHom_of_ne h02.symm h12.symm, FreeGroup.artinInvHom_of_left,
    FreeGroup.artinInvHom_of_right h12, FreeGroup.artinInvHom_of_ne h01 h02]
  group

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` maps `x₁` to `x₀ x₂ x₀⁻¹`. -/
theorem artinWordEquiv_of_one :
    artinWordEquiv figureEightWord (FreeGroup.of (1 : Fin 3)) =
      FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [artinWordEquiv_figureEightWord]
  simp only [map_mul, map_inv, FreeGroup.artinHom_of_left, FreeGroup.artinHom_of_right h01,
    FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_ne h01 h02]

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` maps `x₂` to `x₂⁻¹ x₁⁻¹ x₂ x₀ x₂⁻¹ x₁ x₂`. -/
theorem artinWordEquiv_of_two :
    artinWordEquiv figureEightWord (FreeGroup.of (2 : Fin 3)) =
      (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 *
        (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [artinWordEquiv_figureEightWord]
  simp only [map_mul, map_inv, FreeGroup.artinHom_of_right h01,
    FreeGroup.artinHom_of_ne h02.symm h12.symm, FreeGroup.artinInvHom_of_right h12,
    FreeGroup.artinInvHom_of_ne h01 h02]
  group

/-- The group of the figure-eight knot in its Artin presentation: generators `x₀, x₁, x₂` and
relators `x_k⁻¹ * w(x_k)` for the braid word `w = σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
abbrev ArtinGrp : Type :=
  PresentedGroup (Set.range (artinRelator figureEightWord))

/-- The relation `x₁ = x₀ x₂ x₀⁻¹` of the Artin presentation. -/
theorem of_one_eq :
    (PresentedGroup.of 1 : ArtinGrp) =
      PresentedGroup.of 0 * PresentedGroup.of 2 * (PresentedGroup.of 0)⁻¹ := by
  have h := PresentedGroup.mk_eq_mk_of_inv_mul_mem
    (rels := Set.range (artinRelator figureEightWord)) (x := FreeGroup.of 1)
    (y := artinWordEquiv figureEightWord (FreeGroup.of 1)) ⟨1, rfl⟩
  rw [artinWordEquiv_of_one] at h
  simp only [map_mul, map_inv] at h
  exact h

/-- The relation `x₀ = x₀ x₂ x₀⁻¹ x₂⁻¹ x₁ x₂ x₀ x₂⁻¹ x₀⁻¹` of the Artin presentation. -/
theorem of_zero_eq :
    (PresentedGroup.of 0 : ArtinGrp) =
      PresentedGroup.of 0 * PresentedGroup.of 2 * (PresentedGroup.of 0)⁻¹ *
        (PresentedGroup.of 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 *
        PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹ * (PresentedGroup.of 0)⁻¹ := by
  have h := PresentedGroup.mk_eq_mk_of_inv_mul_mem
    (rels := Set.range (artinRelator figureEightWord)) (x := FreeGroup.of 0)
    (y := artinWordEquiv figureEightWord (FreeGroup.of 0)) ⟨0, rfl⟩
  rw [artinWordEquiv_of_zero] at h
  simp only [map_mul, map_inv] at h
  exact h

/-- In the Artin presentation the generators `x₂` and `x₀` satisfy the relation of the
presentation with two generators. -/
theorem two_generator_relation :
    (PresentedGroup.of 2 : ArtinGrp)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 *
        (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 2 * PresentedGroup.of 0 =
      PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹ * PresentedGroup.of 0 *
        PresentedGroup.of 2 := by
  have h0 := of_zero_eq
  rw [of_one_eq] at h0
  generalize (PresentedGroup.of 0 : ArtinGrp) = x at h0 ⊢
  generalize (PresentedGroup.of 2 : ArtinGrp) = z at h0 ⊢
  have h := congrArg (fun t => x * z⁻¹ * (x⁻¹ * t) * (x * z)) h0
  have e1 : x * z⁻¹ * (x⁻¹ * x) * (x * z) = x * z⁻¹ * x * z := by group
  have e2 : x * z⁻¹ * (x⁻¹ * (x * z * x⁻¹ * z⁻¹ * (x * z * x⁻¹) * z * x * z⁻¹ * x⁻¹)) * (x * z) =
      z⁻¹ * x * z * x⁻¹ * z * x := by group
  exact e2.symm.trans (h.symm.trans e1)

/-- In the Artin presentation, `x₀⁻¹ x₂ x₀ x₂⁻¹` conjugates `x₀` to `x₂`. -/
theorem commutator_mul_of_zero :
    (PresentedGroup.of 0 : ArtinGrp)⁻¹ * PresentedGroup.of 2 * PresentedGroup.of 0 *
        (PresentedGroup.of 2)⁻¹ * PresentedGroup.of 0 =
      PresentedGroup.of 2 * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 2 *
        PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹ := by
  have h0 := two_generator_relation
  generalize (PresentedGroup.of 0 : ArtinGrp) = x at h0 ⊢
  generalize (PresentedGroup.of 2 : ArtinGrp) = z at h0 ⊢
  have h := congrArg (fun t => x⁻¹ * z * t * z⁻¹) h0
  have e1 : x⁻¹ * z * (z⁻¹ * x * z * x⁻¹ * z * x) * z⁻¹ = z * x⁻¹ * z * x * z⁻¹ := by group
  have e2 : x⁻¹ * z * (x * z⁻¹ * x * z) * z⁻¹ = x⁻¹ * z * x * z⁻¹ * x := by group
  exact e2.symm.trans (h.symm.trans e1)

/-- The homomorphism from the group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` to the Artin
presentation of the figure-eight group: `a ↦ x₂`, `b ↦ x₀`, followed by the conjugation by
`x₂⁻¹ x₀ x₂ x₀⁻¹`. -/
noncomputable def ofTwoGenerator : Grp →* ArtinGrp :=
  (MulAut.conj ((PresentedGroup.of 2 : ArtinGrp)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 *
    (PresentedGroup.of 0)⁻¹)).toMonoidHom.comp
    (FigureEightPresentation.lift (PresentedGroup.of 2) (PresentedGroup.of 0)
      two_generator_relation)

/-- The homomorphism `ofTwoGenerator` is a homomorphism followed by a conjugation. -/
theorem ofTwoGenerator_apply (g : Grp) :
    ofTwoGenerator g =
      (PresentedGroup.of 2 : ArtinGrp)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 *
          (PresentedGroup.of 0)⁻¹ *
        FigureEightPresentation.lift (PresentedGroup.of 2) (PresentedGroup.of 0)
          two_generator_relation g *
        ((PresentedGroup.of 2 : ArtinGrp)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 *
          (PresentedGroup.of 0)⁻¹)⁻¹ :=
  rfl

/-- The homomorphism `ofTwoGenerator` maps the meridian `a` to `x₀`. -/
theorem ofTwoGenerator_a : ofTwoGenerator a = PresentedGroup.of 0 := by
  have h0 := two_generator_relation
  rw [ofTwoGenerator_apply, lift_a]
  generalize (PresentedGroup.of 0 : ArtinGrp) = x at h0 ⊢
  generalize (PresentedGroup.of 2 : ArtinGrp) = z at h0 ⊢
  calc z⁻¹ * x * z * x⁻¹ * z * (z⁻¹ * x * z * x⁻¹)⁻¹
      = (z⁻¹ * x * z * x⁻¹ * z * x) * (z⁻¹ * x⁻¹ * z) := by group
    _ = (x * z⁻¹ * x * z) * (z⁻¹ * x⁻¹ * z) := by rw [h0]
    _ = x := by group

/-- The homomorphism `ofTwoGenerator` maps the longitude `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹` to the inverse
of `Braid.figureEightLongitude`. -/
theorem ofTwoGenerator_longitude : ofTwoGenerator longitude = figureEightLongitude⁻¹ := by
  have h0 := commutator_mul_of_zero
  rw [ofTwoGenerator_apply, longitude, figureEightLongitude, of_one_eq]
  simp only [map_mul, map_inv, lift_a, lift_b]
  generalize (PresentedGroup.of 0 : ArtinGrp) = x at h0 ⊢
  generalize (PresentedGroup.of 2 : ArtinGrp) = z at h0 ⊢
  calc z⁻¹ * x * z * x⁻¹ * (x⁻¹ * z * x * z⁻¹ * z⁻¹ * x * z * x⁻¹) * (z⁻¹ * x * z * x⁻¹)⁻¹
      = z⁻¹ * x * z * x⁻¹ * (x⁻¹ * z * x * z⁻¹ * x) * x⁻¹ := by group
    _ = z⁻¹ * x * z * x⁻¹ * (z * x⁻¹ * z * x * z⁻¹) * x⁻¹ := by rw [h0]
    _ = (x * z * x⁻¹ * z⁻¹ * x * z⁻¹ * (x * z * x⁻¹)⁻¹ * z)⁻¹ := by group

/-- The relation `(b⁻¹ a b a⁻¹) b = a (b⁻¹ a b a⁻¹)` of the group with two generators. -/
theorem word_mul_b : b⁻¹ * a * b * a⁻¹ * b = a * (b⁻¹ * a * b * a⁻¹) := by
  have h := congrArg (fun g => b⁻¹ * (a * g) * a⁻¹) rel
  have e1 : b⁻¹ * (a * (b * a⁻¹ * b * a)) * a⁻¹ = b⁻¹ * a * b * a⁻¹ * b := by group
  have e2 : b⁻¹ * (a * (a⁻¹ * b * a * b⁻¹ * a * b)) * a⁻¹ = a * (b⁻¹ * a * b * a⁻¹) := by group
  exact e1.symm.trans (h.symm.trans e2)

/-- The images `b`, `b a b⁻¹`, `a` of `x₀`, `x₁`, `x₂` satisfy the relations of the Artin
presentation. -/
theorem lift_artinRelator :
    ∀ r ∈ Set.range (artinRelator figureEightWord),
      FreeGroup.lift ![b, b * a * b⁻¹, a] r = 1 := by
  rintro _ ⟨k, rfl⟩
  have h1 := rel
  have h2 := word_mul_b
  generalize a = x at h1 h2 ⊢
  generalize b = y at h1 h2 ⊢
  fin_cases k
  · show FreeGroup.lift ![y, y * x * y⁻¹, x] (artinRelator figureEightWord 0) = 1
    rw [artinRelator, artinWordEquiv_of_zero]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    calc y⁻¹ * (y * x * y⁻¹ * x⁻¹ * (y * x * y⁻¹) * x * y * x⁻¹ * y⁻¹)
        = x * y⁻¹ * (x⁻¹ * y * x * y⁻¹ * x * y) * x⁻¹ * y⁻¹ := by group
      _ = x * y⁻¹ * (y * x⁻¹ * y * x) * x⁻¹ * y⁻¹ := by rw [h1]
      _ = 1 := by group
  · show FreeGroup.lift ![y, y * x * y⁻¹, x] (artinRelator figureEightWord 1) = 1
    rw [artinRelator, artinWordEquiv_of_one]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    group
  · show FreeGroup.lift ![y, y * x * y⁻¹, x] (artinRelator figureEightWord 2) = 1
    rw [artinRelator, artinWordEquiv_of_two]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    calc x⁻¹ * (x⁻¹ * (y * x * y⁻¹)⁻¹ * x * y * x⁻¹ * (y * x * y⁻¹) * x)
        = x⁻¹ * x⁻¹ * y * x⁻¹ * (y⁻¹ * x * y * x⁻¹ * y) * x * y⁻¹ * x := by group
      _ = x⁻¹ * x⁻¹ * y * x⁻¹ * (x * (y⁻¹ * x * y * x⁻¹)) * x * y⁻¹ * x := by rw [h2]
      _ = 1 := by group

/-- The homomorphism from the Artin presentation of the figure-eight group to the group
`⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩`: `x₀ ↦ b`, `x₁ ↦ b a b⁻¹`, `x₂ ↦ a`, followed by the
conjugation by the inverse of `a⁻¹ b a b⁻¹`. -/
noncomputable def toTwoGenerator : ArtinGrp →* Grp :=
  (MulAut.conj (a⁻¹ * b * a * b⁻¹)⁻¹).toMonoidHom.comp (PresentedGroup.toGroup lift_artinRelator)

/-- The homomorphism `toTwoGenerator` is a homomorphism followed by a conjugation. -/
theorem toTwoGenerator_apply (g : ArtinGrp) :
    toTwoGenerator g =
      (a⁻¹ * b * a * b⁻¹)⁻¹ * PresentedGroup.toGroup lift_artinRelator g *
        (a⁻¹ * b * a * b⁻¹)⁻¹⁻¹ :=
  rfl

/-- The homomorphism `toTwoGenerator` maps `x₀` to the meridian `a`. -/
theorem toTwoGenerator_of_zero : toTwoGenerator (PresentedGroup.of 0) = a := by
  have h1 := word_mul_a
  rw [toTwoGenerator_apply, PresentedGroup.toGroup.of]
  simp only [Matrix.cons_val_zero]
  generalize a = x at h1 ⊢
  generalize b = y at h1 ⊢
  calc (x⁻¹ * y * x * y⁻¹)⁻¹ * y * (x⁻¹ * y * x * y⁻¹)⁻¹⁻¹
      = (x⁻¹ * y * x * y⁻¹)⁻¹ * (y * (x⁻¹ * y * x * y⁻¹)) := by group
    _ = (x⁻¹ * y * x * y⁻¹)⁻¹ * (x⁻¹ * y * x * y⁻¹ * x) := by rw [h1]
    _ = x := by group

/-- The homomorphism `toTwoGenerator` maps `Braid.figureEightLongitude` to the inverse of the
longitude `b⁻¹ a b a⁻¹ a⁻¹ b a b⁻¹`. -/
theorem toTwoGenerator_figureEightLongitude :
    toTwoGenerator figureEightLongitude = longitude⁻¹ := by
  have h2 := word_mul_b
  rw [toTwoGenerator_apply, longitude, figureEightLongitude]
  simp only [map_mul, map_inv, PresentedGroup.toGroup.of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  generalize a = x at h2 ⊢
  generalize b = y at h2 ⊢
  have h3 : y * x * y⁻¹ * x⁻¹ * y * x⁻¹ = x * y⁻¹ * x⁻¹ * y := by
    have h := congrArg (fun t => y * (x⁻¹ * t)⁻¹ * x⁻¹) h2
    have e1 : y * (x⁻¹ * (y⁻¹ * x * y * x⁻¹ * y))⁻¹ * x⁻¹ = x * y⁻¹ * x⁻¹ * y := by group
    have e2 : y * (x⁻¹ * (x * (y⁻¹ * x * y * x⁻¹)))⁻¹ * x⁻¹ = y * x * y⁻¹ * x⁻¹ * y * x⁻¹ := by
      group
    exact e2.symm.trans (h.symm.trans e1)
  calc (x⁻¹ * y * x * y⁻¹)⁻¹ * (y * x * y⁻¹ * x⁻¹ * y * x⁻¹ * (y * x * y⁻¹)⁻¹ * x) *
        (x⁻¹ * y * x * y⁻¹)⁻¹⁻¹
      = y * x⁻¹ * y⁻¹ * x * (y * x * y⁻¹ * x⁻¹ * y * x⁻¹) := by group
    _ = y * x⁻¹ * y⁻¹ * x * (x * y⁻¹ * x⁻¹ * y) := by rw [h3]
    _ = (y⁻¹ * x * y * x⁻¹ * x⁻¹ * y * x * y⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left (by group)

section Curve

variable {K : Type*} [Field K]

/-- The curve of the figure-eight knot is invariant under `l ↦ l⁻¹`. -/
theorem curve_inv_left {l : K} (hl : l ≠ 0) (m : K) : curve l⁻¹ m = 0 ↔ curve l m = 0 := by
  have h : curve l⁻¹ m * l ^ 2 = curve l m := by
    unfold curve
    field_simp
    ring
  rw [← h, mul_eq_zero, or_iff_left (pow_ne_zero 2 hl)]

/-- The curve of the figure-eight knot is invariant under `m ↦ m⁻¹`. -/
theorem curve_inv_right (l : K) {m : K} (hm : m ≠ 0) : curve l m⁻¹ = 0 ↔ curve l m = 0 := by
  have h : curve l m⁻¹ * m ^ 8 = curve l m := by
    unfold curve
    field_simp
    ring
  rw [← h, mul_eq_zero, or_iff_left (pow_ne_zero 8 hm)]

/-- The points with `m ≠ 0` of the line `l = 1` and of the curve of the figure-eight knot form a
set that is invariant under `l ↦ l⁻¹`. -/
theorem ne_zero_and_eq_one_or_curve_inv_left (l m : K) :
    (m ≠ 0 ∧ (l⁻¹ = 1 ∨ curve l⁻¹ m = 0)) ↔ (m ≠ 0 ∧ (l = 1 ∨ curve l m = 0)) := by
  refine and_congr_right fun hm => ?_
  by_cases hl : l = 0
  · rw [hl, _root_.inv_zero]
  · rw [inv_eq_one, curve_inv_left hl]

/-- The points with `m ≠ 0` of the line `l = 1` and of the curve of the figure-eight knot form a
set that is invariant under `m ↦ m⁻¹`. -/
theorem ne_zero_and_eq_one_or_curve_inv_right (l m : K) :
    (m⁻¹ ≠ 0 ∧ (l = 1 ∨ curve l m⁻¹ = 0)) ↔ (m ≠ 0 ∧ (l = 1 ∨ curve l m = 0)) := by
  rw [ne_eq, inv_eq_zero]
  exact and_congr_right fun hm => by rw [curve_inv_right l hm]

/-- The inverse of a matrix of `SL₂` is upper triangular with upper left entry `c` exactly when
the matrix is upper triangular with upper left entry `c⁻¹`. -/
theorem inv_apply_iff (A : SpecialLinearGroup (Fin 2) K) (c : K) :
    (A⁻¹ 1 0 = 0 ∧ A⁻¹ 0 0 = c) ↔ (A 1 0 = 0 ∧ A 0 0 = c⁻¹) := by
  rw [inv_apply_one_zero, neg_eq_zero]
  refine and_congr_right fun hA => ?_
  rw [inv_apply_zero_zero_eq_inv hA, inv_eq_iff_eq_inv]

end Curve

/-- The pairs of upper left entries for the Artin presentation of the figure-eight group, with
the meridian `x₀` and the inverse of `Braid.figureEightLongitude`: the points with `m ≠ 0` of the
line `l = 1` and of the curve of the figure-eight knot. -/
theorem exists_hom_inv_iff (l m : ℂ) :
    (∃ ρ : ArtinGrp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ figureEightLongitude⁻¹) 1 0 = 0 ∧ (ρ (PresentedGroup.of 0)) 1 0 = 0 ∧
        (ρ figureEightLongitude⁻¹) 0 0 = l ∧ (ρ (PresentedGroup.of 0)) 0 0 = m) ↔
      m ≠ 0 ∧ (l = 1 ∨ curve l m = 0) := by
  have h := FigureEightPresentation.exists_hom_iff ![l, m]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ.comp ofTwoGenerator, ?_, ?_, ?_, ?_⟩
    · rw [MonoidHom.comp_apply, ofTwoGenerator_longitude]
      exact h1
    · rw [MonoidHom.comp_apply, ofTwoGenerator_a]
      exact h2
    · rw [MonoidHom.comp_apply, ofTwoGenerator_longitude]
      exact h3
    · rw [MonoidHom.comp_apply, ofTwoGenerator_a]
      exact h4
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    refine ⟨ρ.comp toTwoGenerator, ?_, ?_, ?_, ?_⟩
    · rw [MonoidHom.comp_apply, map_inv, toTwoGenerator_figureEightLongitude, inv_inv]
      exact h1
    · rw [MonoidHom.comp_apply, toTwoGenerator_of_zero]
      exact h2
    · rw [MonoidHom.comp_apply, map_inv, toTwoGenerator_figureEightLongitude, inv_inv]
      exact h3
    · rw [MonoidHom.comp_apply, toTwoGenerator_of_zero]
      exact h4

/-- The pairs of upper left entries for the Artin presentation of the figure-eight group, with
the meridian `x₀` and the longitude `Braid.figureEightLongitude` or its inverse. -/
theorem exists_hom_of_zero_iff (ℓ : ArtinGrp)
    (hℓ : ℓ = figureEightLongitude ∨ ℓ = figureEightLongitude⁻¹) (l m : ℂ) :
    (∃ ρ : ArtinGrp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ ℓ) 1 0 = 0 ∧ (ρ (PresentedGroup.of 0)) 1 0 = 0 ∧
        (ρ ℓ) 0 0 = l ∧ (ρ (PresentedGroup.of 0)) 0 0 = m) ↔
      m ≠ 0 ∧ (l = 1 ∨ curve l m = 0) := by
  rcases hℓ with rfl | rfl
  · rw [← ne_zero_and_eq_one_or_curve_inv_left, ← exists_hom_inv_iff]
    refine exists_congr fun ρ => ?_
    rw [map_inv]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h1', h3'⟩ := (inv_apply_iff _ _).2 ⟨h1, h3.trans (inv_inv l).symm⟩
      exact ⟨h1', h2, h3', h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h1', h3'⟩ := (inv_apply_iff _ _).1 ⟨h1, h3⟩
      exact ⟨h1', h2, h3'.trans (inv_inv l), h4⟩
  · exact exists_hom_inv_iff l m

/-- The pairs of upper left entries for the Artin presentation of the figure-eight group: for
the meridian `x₀` and the longitude `Braid.figureEightLongitude`, each of them up to inversion,
the pairs `(l, m)` of upper left entries of the images of the longitude and of the meridian under
the representations in `SL₂(ℂ)` that make both upper triangular are the pairs with `m ≠ 0` and
`l = 1` or `m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴ = 0`. -/
theorem exists_hom_iff (μ ℓ : ArtinGrp)
    (hμ : μ = PresentedGroup.of 0 ∨ μ = (PresentedGroup.of 0)⁻¹)
    (hℓ : ℓ = figureEightLongitude ∨ ℓ = figureEightLongitude⁻¹) (v : Fin 2 → ℂ) :
    (∃ ρ : ArtinGrp →* SpecialLinearGroup (Fin 2) ℂ,
      (ρ ℓ) 1 0 = 0 ∧ (ρ μ) 1 0 = 0 ∧ (ρ ℓ) 0 0 = v 0 ∧ (ρ μ) 0 0 = v 1) ↔
      v 1 ≠ 0 ∧ (v 0 = 1 ∨ curve (v 0) (v 1) = 0) := by
  rcases hμ with rfl | rfl
  · exact exists_hom_of_zero_iff ℓ hℓ _ _
  · rw [← ne_zero_and_eq_one_or_curve_inv_right, ← exists_hom_of_zero_iff ℓ hℓ]
    refine exists_congr fun ρ => ?_
    rw [map_inv]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h2', h4'⟩ := (inv_apply_iff _ _).1 ⟨h2, h4⟩
      exact ⟨h1, h2', h3, h4'⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h2', h4'⟩ := (inv_apply_iff _ _).2 ⟨h2, h4⟩
      exact ⟨h1, h2', h3, h4'⟩

end FigureEightArtin

open Braid PlaneLocus

/-- The eigenvalue set of the group of the figure-eight knot in its Artin presentation, with the
meridian `x₀` and the longitude `Braid.figureEightLongitude`, each of them up to inversion: the
points with `m ≠ 0` of the line `l = 1`, which come from the abelian representations, and of the
curve `m⁴ + l (-1 + m² + 2 m⁴ + m⁶ - m⁸) + l² m⁴ = 0`. -/
theorem eigenvalueSet_figureEight_artin
    (μ ℓ : PresentedGroup (Set.range (artinRelator figureEightWord)))
    (hμ : μ = PresentedGroup.of 0 ∨ μ = (PresentedGroup.of 0)⁻¹)
    (hℓ : ℓ = figureEightLongitude ∨ ℓ = figureEightLongitude⁻¹) :
    eigenvalueSet _ ℓ μ =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 +
        x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) + x 0 ^ 2 * x 1 ^ 4 = 0)} :=
  Set.ext (FigureEightArtin.exists_hom_iff μ ℓ hμ hℓ)

/-- The A-polynomial of the group of the figure-eight knot in its Artin presentation, with the
meridian `x₀` and the longitude `Braid.figureEightLongitude`, each of them up to inversion, is
`(X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 - (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)`,
that is `(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)`. -/
theorem isAPolynomial_figureEight_artin
    (μ ℓ : PresentedGroup (Set.range (artinRelator figureEightWord)))
    (hμ : μ = PresentedGroup.of 0 ∨ μ = (PresentedGroup.of 0)⁻¹)
    (hℓ : ℓ = figureEightLongitude ∨ ℓ = figureEightLongitude⁻¹) :
    IsAPolynomial _ ℓ μ
      ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)) := by
  have hA : ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
      MvPolynomial (Fin 2) ℤ) =
      (X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
        X 0 ^ 2 * X 1 ^ 4) := by
    ring
  rw [hA]
  refine ⟨fun d hd => isUnit_of_C_dvd_figureEight hd, ?_, ?_⟩
  · rw [map_figureEight]
    exact squarefree_figureEight
  · rw [map_figureEight, deformationVariety, eigenvalueSet_figureEight_artin μ ℓ hμ hℓ,
      purePart_one_figureEight]

end APolynomial
