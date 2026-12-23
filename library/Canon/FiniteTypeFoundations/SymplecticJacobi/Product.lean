import Canon.FiniteTypeFoundations.SymplecticJacobi.Contraction
import Canon.Jacobi.Union
import Canon.Lemmas.LMO.UnionGraft
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The product and the bracket of symplectic Jacobi diagrams

For a bilinear form `ω` on `H`, the product `D ⋆ E` is the sum over all ways of gluing some legs of
`D` to some legs of `E`, a glued pair `(v, w)` counting `(1/2) ω(c v, c w)`, and the bracket is the
commutator of this product.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.Space.star ω`: the product `⋆`.
* `FiniteTypeFoundations.SymplecticJacobi.Space.bracket ω`: the bracket `[-, -]`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {L M : Type}
variable [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- Every point of the first set precedes every point of the second. -/
def leftBeforeRight (a b : L ⊕ M) : Prop := a.isLeft ∧ b.isRight

@[simp]
theorem precedingHalf_leftBeforeRight (a b : L ⊕ M) :
    precedingHalf leftBeforeRight a b = if a.isLeft ∧ b.isRight then 1 / 2 else 0 := by
  by_cases h : a.isLeft ∧ b.isRight
  · rw [precedingHalf_of (r := leftBeforeRight) h, if_pos h]
  · rw [precedingHalf_of_not (r := leftBeforeRight) h, if_neg h]

/-- The product on graphs with fixed points: the sum, over the ways of gluing some points of the
first graph to some of the second, with weight `(1/2) ω` for each glued pair. -/
def starPoints (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (c : L → H) (d : M → H) :
    Jacobi.Space ℚ L →ₗ[ℚ] Jacobi.Space ℚ M →ₗ[ℚ] Space H :=
  (Jacobi.Space.union ℚ).compr₂ (chiInverse ω leftBeforeRight (Sum.elim c d))

theorem starPoints_apply (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (c : L → H) (d : M → H)
    (x : Jacobi.Space ℚ L) (y : Jacobi.Space ℚ M) :
    starPoints ω c d x y =
      chiInverse ω leftBeforeRight (Sum.elim c d) (Jacobi.Space.union ℚ x y) := rfl

variable {L' M' : Type} [Fintype L'] [DecidableEq L'] [Fintype M'] [DecidableEq M']

/-- The product on graphs with fixed points does not depend on the names of the points. -/
theorem starPoints_relabelLegs (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (c : L' → H) (d : M' → H) (e : L ≃ L')
    (f : M ≃ M') (x : Jacobi.Space ℚ L) (y : Jacobi.Space ℚ M) :
    starPoints ω c d (Jacobi.Space.relabelLegs ℚ e x) (Jacobi.Space.relabelLegs ℚ f y) =
      starPoints ω (c ∘ e) (d ∘ f) x y := by
  rw [starPoints_apply, starPoints_apply, Jacobi.Space.union_relabelLegs, chiInverse_relabelLegs]
  congr 2
  · funext a b
    rcases a with a | a <;> rcases b with b | b <;> rfl
  · funext a
    rcases a with a | a <;> rfl

omit [AddCommGroup H] [Module ℚ H] [Fintype L] [Fintype M] in
theorem elim_update_right (c : L → H) (d : M → H) (l : M) (a : H) :
    Sum.elim c (Function.update d l a) = Function.update (Sum.elim c d) (Sum.inr l) a := by
  funext x
  rcases x with x | x
  · simp
  · by_cases h : x = l
    · subst h; simp
    · simp [h]

omit [AddCommGroup H] [Module ℚ H] [Fintype L] [Fintype M] in
theorem elim_update_left (c : L → H) (d : M → H) (l : L) (a : H) :
    Sum.elim (Function.update c l a) d = Function.update (Sum.elim c d) (Sum.inl l) a := by
  funext x
  rcases x with x | x
  · by_cases h : x = l
    · subst h; simp
    · simp [h]
  · simp

/-- The product of a fixed graph with points coloured by `c` and of a coloured diagram. -/
def starRight (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (L : Type) [Fintype L] [DecidableEq L] (c : L → H) :
    Space H →ₗ[ℚ] Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  lift (fun _ _ _ d => ((starPoints ω c d).compl₂ strutFree).flip)
    (fun _ _ _ _ _ _ e d x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, strutFree_relabelLegs]
      have := starPoints_relabelLegs ω c d (Equiv.refl L) e y (strutFree x)
      rwa [relabelLegs_refl'] at this)
    (fun _ _ _ d l a b => LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
        starPoints_apply, chiInverse, LinearMap.comp_apply, elim_update_right]
      exact (exists_linearMap_contraction_update ω _ _ _ _).1 a b)
    (fun _ _ _ d l r a => LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, LinearMap.smul_apply,
        starPoints_apply, chiInverse, LinearMap.comp_apply, elim_update_right]
      exact (exists_linearMap_contraction_update ω _ _ _ _).2 r a)
    (fun n m' D d h => LinearMap.ext fun y => by
      simp [LinearMap.flip_apply, LinearMap.compl₂_apply, h])

theorem starRight_ofFin (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) {L : Type} [Fintype L] [DecidableEq L]
    (c : L → H) {n m' : ℕ}
    (E : Diagram (Fin n) (Fin m')) (d : Fin m' → H) (x : Jacobi.Space ℚ L) :
    starRight ω L c (ofFin E d) x = starPoints ω c d x (strutFree (Jacobi.Space.of ℚ n E)) := by
  rw [starRight, lift_ofFin]
  rfl

/-- The product `⋆` of symplectic Jacobi diagrams for a bilinear form `ω` on `H`: for diagrams `D`
and `E` it is the sum, over all ways `β` of identifying some legs `V'` of `D` with as many legs of
`E`, the empty one included, of `(1/2) ^ |V'| ∏ ω (c v) (c (β v))` times the diagram in which each
leg `v` of `V'` is glued to `β v`, the remaining legs keeping their colours.

See more: chm-functorial-lmo-invariant p.44, D ⋆ E on A^Y(⌊g⌉⁺ ∪ ⌊g⌉⁻); chm-functorial-lmo-invariant p.45, D ⋆ E as gluings of i⁺ of D to i⁻ of E; habiro-massuyeau-symplectic-jacobi-diagrams p.1, Prop. 3.3, D ⋆ E on A(H_ℚ)
Convention: sources differ; `ω` is any bilinear form. ω = 2δ(i⁺, i⁻) on colours ⌊g⌉⁺ ∪ ⌊g⌉⁻ gives CHM's ⋆ on A^Y, weight one (test `star_colourMap_eq_stackGlue`); the intersection form gives Habiro–Massuyeau's ⋆ on A(H_ℚ), weight ω/2. Neither space has strut components. -/
def star (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) : Space H →ₗ[ℚ] Space H →ₗ[ℚ] Space H :=
  lift (fun L _ _ c => ((starRight ω L c).compl₂ strutFree).flip)
    (fun _ _ _ _ _ _ e c x => hom_ext fun n m' E d => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, starRight_ofFin,
        strutFree_relabelLegs]
      have := starPoints_relabelLegs ω c d e (Equiv.refl _) (strutFree x)
        (strutFree (Jacobi.Space.of ℚ n E))
      rwa [relabelLegs_refl'] at this)
    (fun _ _ _ c l a b => LinearMap.ext fun x => hom_ext fun n m' E d => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
        starRight_ofFin, starPoints_apply, chiInverse, LinearMap.comp_apply, elim_update_left]
      exact (exists_linearMap_contraction_update ω _ _ _ _).1 a b)
    (fun _ _ _ c l r a => LinearMap.ext fun x => hom_ext fun n m' E d => by
      simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, LinearMap.smul_apply,
        starRight_ofFin, starPoints_apply, chiInverse, LinearMap.comp_apply, elim_update_left]
      exact (exists_linearMap_contraction_update ω _ _ _ _).2 r a)
    (fun n m D c h => LinearMap.ext fun y => by
      simp [LinearMap.flip_apply, LinearMap.compl₂_apply, h])

/-- The value of the product on two diagrams without strut component. -/
theorem star_ofFin (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m))
    (c : Fin m → H) (E : Diagram (Fin n') (Fin m')) (d : Fin m' → H) :
    star ω (ofFin D c) (ofFin E d) =
      starPoints ω c d (strutFree (Jacobi.Space.of ℚ n D))
        (strutFree (Jacobi.Space.of ℚ n' E)) := by
  rw [star, lift_ofFin]
  simp only [LinearMap.flip_apply, LinearMap.compl₂_apply, starRight_ofFin]

/-- The product of two graphs without strut, as the weighted sum over the gluings of their
disjoint union. -/
theorem star_ofFin_union (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m))
    (hD : D.LegsOnVertices) (c : Fin m → H) (E : Diagram (Fin n') (Fin m'))
    (hE : E.LegsOnVertices) (d : Fin m' → H) :
    star ω (ofFin D c) (ofFin E d) =
      contraction ω (precedingHalf leftBeforeRight) (Sum.elim c d) ((D.sum E).cls ℚ) := by
  rw [star_ofFin, starPoints_apply, strutFree_of, strutFree_of, if_pos hD, if_pos hE,
    Jacobi.Space.union_of_of, chiInverse_cls]
  rintro (l | l)
  · obtain ⟨⟨v, i⟩, hv⟩ := hD l
    exact ⟨(Sum.inl v, i), (D.sum_pair_inl E (Sum.inr l)).trans (by rw [hv]; rfl)⟩
  · obtain ⟨⟨v, i⟩, hv⟩ := hE l
    exact ⟨(Sum.inr v, i), (D.sum_pair_inr E (Sum.inr l)).trans (by rw [hv]; rfl)⟩

/-- The bracket `[D, E] = D ⋆ E - E ⋆ D` of symplectic Jacobi diagrams for a bilinear form `ω`
on `H`. When `ω` is alternating the gluings of an even number of pairs cancel, and it is the sum
over the gluings of an odd number `r` of pairs with weight `(1/2) ^ (r - 1) ∏ ω`.

See more: chm-functorial-lmo-invariant p.47, [x, y] := x ⋆ y - y ⋆ x; habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, [D,E]_⋆ = D ⋆ E - E ⋆ D
Convention: the commutator of `star` for any bilinear `ω`: with ω = 2δ(i⁺, i⁻) CHM's bracket on A^Y (test `bracket_colourMap_eq_stackGlue`), with the intersection form Habiro–Massuyeau's on A(H_ℚ). It is defined on all of A(H); A^{Y,c}, resp. A^c(H_ℚ), is its restriction, and holds no strut. -/
def bracket (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) : Space H →ₗ[ℚ] Space H →ₗ[ℚ] Space H :=
  star ω - (star ω).flip

theorem bracket_apply (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (x y : Space H) :
    bracket ω x y = star ω x y - star ω y x := rfl

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
