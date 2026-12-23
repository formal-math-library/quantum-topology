/-
The part with one strand of a type D structure over the algebra of the torus circle.
-/
import Canon.BorderedFloer.TypeD
import Canon.BorderedFloer.TypeDStructure
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Winding
import Canon.Lemmas.BorderedFloer.TorusPart.Algebra

/-!
# Type D structures over the algebra of the torus circle

The generators of a type D structure in the idempotents of one pair, with the parts with one
strand of its coefficients, are a type D structure over the torus algebra.  Homotopy equivalent
structures have homotopy equivalent parts.

## Main definitions

* `BorderedFloer.TorusPart.typeDPart`: the part with one strand.

## Main results

* `BorderedFloer.TorusPart.isHomotopyEquivalent_typeDPart`: equivalent structures have equivalent
  parts.
* `BorderedFloer.TorusPart.typeDPart_isHomotopyEquivalent`: the part up to names.
-/

namespace BorderedFloer.TorusPart

open Finset AnalyticDiagramTest

/-- The generators in the idempotents of one pair. -/
abbrev PartGen (N : TypeDStructure (borderedDGA torusCircle.reverse)) : Type :=
  {x : N.Gen // (N.idem x).card = 1}

/-- The idempotent of the torus algebra of a set of one pair of the reversed circle. -/
def partIdem (s : Finset (Fin (2 * 1))) : ZMod 2 :=
  if s = {1} then 0 else 1

/-- The idempotents of one pair. -/
theorem algebraPart_ι {s : Finset (Fin (2 * 1))} (h : s.card = 1) :
    algebraPart ((borderedDGA torusCircle.reverse).ι s) = TorusAlgebra.ι (partIdem s) := by
  have key : ∀ s : Finset (Fin 2), s.card = 1 → s = {1} ∨ s ≠ {1} ∧ s = {0} := by decide
  refine (algebraPart_idempotent s).trans ?_
  rcases key s h with e | ⟨e, e'⟩
  · rw [if_pos e, partIdem, if_pos e]
  · rw [if_neg e, if_pos e', partIdem, if_neg e]

/-- The other idempotents. -/
theorem algebraPart_ι_eq_zero {s : Finset (Fin (2 * 1))} (h : s.card ≠ 1) :
    algebraPart ((borderedDGA torusCircle.reverse).ι s) = 0 := by
  refine (algebraPart_idempotent s).trans ?_
  rw [if_neg, if_neg] <;> rintro rfl <;> exact h rfl

variable {N N' N'' : TypeDStructure (borderedDGA torusCircle.reverse)}

/-- The part with one strand of a matrix between generators. -/
noncomputable def matrixPart
    (f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)) :
    Matrix (PartGen N) (PartGen N') TorusAlgebra :=
  Matrix.of fun x y => algebraPart (f x.1 y.1)

theorem matrixPart_apply (f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse))
    (x : PartGen N) (y : PartGen N') : matrixPart f x y = algebraPart (f x.1 y.1) :=
  rfl

theorem matrixPart_add (f g : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)) :
    matrixPart (f + g) = matrixPart f + matrixPart g :=
  Matrix.ext fun _ _ => map_add algebraPart _ _

theorem matrixPart_map (f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)) :
    matrixPart (N := N) (N' := N') (f.map (borderedDGA torusCircle.reverse).d) = 0 :=
  Matrix.ext fun _ _ => algebraPart_differential _

/-- **Products of compatible matrices go to products.** -/
theorem matrixPart_mul {f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)}
    (hf : TypeDStructure.IsCompatible N N' f)
    (g : Matrix N'.Gen N''.Gen (MatchedAlgebra torusCircle.reverse)) :
    matrixPart (N := N) (N' := N'') (f * g) = matrixPart f * matrixPart g := by
  refine Matrix.ext fun x z => ?_
  rw [matrixPart_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  have hzero : ∀ y ∉ Set.range (Subtype.val : PartGen N' → N'.Gen),
      algebraPart (f x.1 y * g y z.1) = 0 := fun y hy => by
    have h : algebraPart (f x.1 y) = 0 := by
      rw [← hf x.1 y, map_mul, algebraPart_ι_eq_zero fun h => hy ⟨⟨y, h⟩, rfl⟩, mul_zero]
    rw [map_mul, h, zero_mul]
  exact (Fintype.sum_of_injective Subtype.val Subtype.val_injective
    (fun y : PartGen N' => matrixPart f x y * matrixPart g y z)
    (fun y => algebraPart (f x.1 y * g y z.1)) hzero fun y => (map_mul algebraPart _ _).symm).symm

/-- Compatible matrices have compatible parts. -/
theorem matrixPart_compatible {f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)}
    (hf : TypeDStructure.IsCompatible N N' f) (x : PartGen N) (y : PartGen N') :
    TorusAlgebra.ι (partIdem (N.idem x.1)) * matrixPart f x y *
      TorusAlgebra.ι (partIdem (N'.idem y.1)) = matrixPart f x y := by
  rw [← algebraPart_ι x.2, ← algebraPart_ι y.2, matrixPart_apply, ← map_mul, ← map_mul, hf]

variable (N) in
/-- **The part with one strand** of a type D structure over the algebra of the reversed torus
circle, a type D structure over the torus algebra. -/
noncomputable def typeDPart : TypeD (PartGen N) where
  idem x := partIdem (N.idem x.1)
  δ := matrixPart N.δ
  idem_mul_δ_mul_idem := matrixPart_compatible N.idem_mul_δ_mul_idem
  δ_mul_δ := by
    have h := congrArg (matrixPart (N := N) (N' := N)) N.relation
    rw [matrixPart_add, matrixPart_map, add_zero, matrixPart_mul N.idem_mul_δ_mul_idem] at h
    exact h.trans (Matrix.ext fun _ _ => map_zero algebraPart)

/-- The part of a boundary. -/
theorem matrixPart_boundary {f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)}
    (hf : TypeDStructure.IsCompatible N N' f) :
    matrixPart (TypeDStructure.boundary N N' f) =
      (typeDPart N).δ * matrixPart f + matrixPart f * (typeDPart N').δ := by
  rw [TypeDStructure.boundary, matrixPart_add, matrixPart_add, matrixPart_map, add_zero,
    matrixPart_mul N.idem_mul_δ_mul_idem, matrixPart_mul hf]
  rfl

/-- The part of the identity. -/
theorem matrixPart_identity :
    matrixPart (TypeDStructure.identity N) = (typeDPart N).idMatrix := by
  refine Matrix.ext fun x y => ?_
  rw [matrixPart_apply, TypeDStructure.identity, TypeD.idMatrix]
  by_cases h : x = y
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, algebraPart_ι x.2]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun e => h (Subtype.ext e),
      map_zero]

/-- The part of a composite that is homotopic to the identity. -/
theorem matrixPart_of_isHomotopic {f : Matrix N.Gen N'.Gen (MatchedAlgebra torusCircle.reverse)}
    {g : Matrix N'.Gen N.Gen (MatchedAlgebra torusCircle.reverse)}
    (hf : TypeDStructure.IsCompatible N N' f)
    (h : TypeDStructure.IsHomotopic N N (f * g) (TypeDStructure.identity N)) :
    ∃ k, (typeDPart N).IsCompatible (typeDPart N) k ∧ matrixPart f * matrixPart g =
      (typeDPart N).idMatrix + (typeDPart N).δ * k + k * (typeDPart N).δ := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨matrixPart k, matrixPart_compatible hk, ?_⟩
  rw [← matrixPart_mul hf, sub_eq_iff_eq_add.1 e, matrixPart_add, matrixPart_boundary hk,
    matrixPart_identity, add_comm, add_assoc]

/-- **Homotopy equivalent structures have homotopy equivalent parts.** -/
theorem isHomotopyEquivalent_typeDPart (h : N.IsHomotopyEquivalent N') :
    (typeDPart N).IsHomotopyEquivalent (typeDPart N') := by
  obtain ⟨f, g, hf, hg, h₁, h₂⟩ := h
  obtain ⟨k, hk, e⟩ := matrixPart_of_isHomotopic hf.1 h₁
  obtain ⟨l, hl, e'⟩ := matrixPart_of_isHomotopic hg.1 h₂
  refine ⟨matrixPart f, matrixPart g, k, l, matrixPart_compatible hf.1, matrixPart_compatible hg.1,
    hk, hl, ?_, ?_, e, e'⟩
  · rw [← matrixPart_boundary hf.1, hf.2]
    exact Matrix.ext fun _ _ => map_zero algebraPart
  · rw [← matrixPart_boundary hg.1, hg.2]
    exact Matrix.ext fun _ _ => map_zero algebraPart

variable {G : Type*} [Fintype G] [DecidableEq G] {X : TypeD G}

/-- **The part with one strand, up to names**, when every generator is in the idempotent of one
pair. -/
theorem typeDPart_isHomotopyEquivalent (e : N.Gen ≃ G) (hc : ∀ x, (N.idem x).card = 1)
    (hi : ∀ x, X.idem (e x) = partIdem (N.idem x))
    (hδ : ∀ x y, X.δ (e x) (e y) = algebraPart (N.δ x y)) :
    (typeDPart N).IsHomotopyEquivalent X :=
  CurveUniqueness.isHomotopyEquivalent_of_renaming ((Equiv.subtypeUnivEquiv hc).trans e)
    (fun x => hi x.1) fun x y => hδ x.1 y.1

end BorderedFloer.TorusPart
