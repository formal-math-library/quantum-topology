import Canon.Algebra.Module.GradedModule.Filtration.Decreasing

namespace GradedModule.Widening.AssociatedGradedModule

open GradedModule

/-- The filtration of the graded `ℤ`-module with `ℤ` in every degree given by `F_p = ℤ` for
`p ≥ -1` and `F_p = 0` for `p < -1`, so that `F_{-1} ≠ 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.3.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
def shifted : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece p _ := if -1 ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The dropped assumption fails at the instance: `F_{-1}` of `shifted` is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
theorem not_shifted_piece_neg_one_eq_bot : ¬ ∀ n, shifted.piece (-1) n = ⊥ := by
  intro h
  have h0 := h 0
  simp [shifted] at h0

/-- The declaration evaluated at the instance: `E⁰_{-1,1} = (F_{-1} / F_{-2})_0` is nonzero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.3.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
theorem nontrivial_shifted_associatedGraded : Nontrivial (shifted.associatedGraded (-1, 1)) :=
  Submodule.Quotient.nontrivial_iff.2 (by
    rw [Ne, Submodule.comap_subtype_eq_top]
    simp [shifted])

/-- The map of `E⁰_{-1,1}` induced by the identity of `shifted` is not zero: it sends the class
of `1` to itself, and that class is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.3.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
theorem shifted_associatedGradedMap_id_ne_zero :
    shifted.associatedGradedMap shifted (fun _ => LinearMap.id) (fun _ _ _ hx => hx) (-1, 1) ≠
      0 := by
  intro h
  have h1 : (1 : ℤ) ∈ shifted.piece (-1) ((-1 : ℤ) + 1) := by simp [shifted]
  have h2 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨1, h1⟩)
  rw [Filtration.associatedGradedMap, Submodule.mapQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero] at h2
  change (1 : ℤ) ∈ shifted.piece (-1 - 1) ((-1 : ℤ) + 1) at h2
  simp [shifted] at h2

/-- The standard case: under the convention `F_{-1} = 0`, every `E⁰_{-1,q}` is `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.3.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
theorem subsingleton_associatedGraded_neg_one {R : Type*} [CommRing R] {A : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (F : Filtration R A)
    (h : ∀ n, F.piece (-1) n = ⊥) (q : ℤ) : Subsingleton (F.associatedGraded (-1, q)) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  dsimp only
  rw [h]
  exact bot_le

/-- The graded module of the instance is not concentrated in one degree: for every `d` there is
a degree `n ≠ d` with `A_n = ℤ` nonzero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.3.
See more: Schnell, Algebraic D-modules.
Catalogue: ht-def-associated-graded-module. -/
theorem not_concentrated : ¬ ∃ d : ℤ, ∀ n : ℤ, n ≠ d → Subsingleton ((fun _ : ℤ => ℤ) n) := by
  rintro ⟨d, hd⟩
  have h := (hd (d + 1) (by omega)).elim (0 : ℤ) 1
  exact zero_ne_one h

end GradedModule.Widening.AssociatedGradedModule
