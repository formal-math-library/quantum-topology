/-
The tensor product of Lagrangian q-cobordisms is a functor.
-/
import Canon.FiniteTypeFoundations.Cobordism.Parenthesized
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Interchange

/-!
# The tensor product respects composition

## Main results

* `FiniteTypeFoundations.CobordismClass.comp_tensor`, `LagrangianClass.comp_tensor`: the
  interchange law for classes.
* `FiniteTypeFoundations.LCobQ.tensorHom_comp`.
-/

open CategoryTheory

noncomputable section

namespace FiniteTypeFoundations

variable {g h m n f k : ℕ}

/-- **The interchange law** for classes of cobordisms. -/
theorem CobordismClass.comp_tensor (a : CobordismClass g m) (b : CobordismClass h n)
    (a' : CobordismClass m f) (b' : CobordismClass n k) :
    comp (tensor a b) (tensor a' b') = tensor (comp a a') (comp b b') := by
  induction a using Quot.ind with | mk M => ?_
  induction b using Quot.ind with | mk N => ?_
  induction a' using Quot.ind with | mk M' => ?_
  induction b' using Quot.ind with | mk N' => ?_
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  obtain ⟨P', hP'⟩ := Cobordism.exists_isTensor M' N'
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite P P'
  obtain ⟨A, hA⟩ := Cobordism.exists_isComposite M M'
  obtain ⟨B, hB⟩ := Cobordism.exists_isComposite N N'
  obtain ⟨T, hT⟩ := Cobordism.exists_isTensor A B
  rw [tensor_mk hP, tensor_mk hP', show comp (Quot.mk _ M) (Quot.mk _ M') = Quot.mk _ A from
    comp_mk hA, show comp (Quot.mk _ N) (Quot.mk _ N') = Quot.mk _ B from comp_mk hB, tensor_mk hT]
  exact (comp_mk hQ).trans (Quot.sound (hQ.equivalent_interchange hP hP' hA hB hT))

/-- **The interchange law** for classes of Lagrangian cobordisms. -/
theorem LagrangianClass.comp_tensor (a : LagrangianClass g m) (b : LagrangianClass h n)
    (a' : LagrangianClass m f) (b' : LagrangianClass n k) :
    comp (a.tensor b) (a'.tensor b') = (comp a a').tensor (comp b b') :=
  Subtype.ext (CobordismClass.comp_tensor a.1 b.1 a'.1 b'.1)

/-- Composition commutes with renaming the genera. -/
theorem LagrangianClass.comp_cast {g' m' f' : ℕ} (e₁ : g = g') (e₂ : m = m') (e₃ : f = f')
    (a : LagrangianClass g m) (b : LagrangianClass m f) :
    comp (cast (congrArg₂ LagrangianClass e₁ e₂) a) (cast (congrArg₂ LagrangianClass e₂ e₃) b) =
      cast (congrArg₂ LagrangianClass e₁ e₃) (comp a b) := by
  subst e₁ e₂ e₃
  rfl

/-- **The tensor product of morphisms respects composition.** -/
theorem LCobQ.tensorHom_comp {a a' a'' b b' b'' : LCobQ} (u : a ⟶ a') (u' : a' ⟶ a'')
    (v : b ⟶ b') (v' : b' ⟶ b'') :
    tensorHom (u ≫ u') (v ≫ v') = tensorHom u v ≫ tensorHom u' v' :=
  ((congrArg (cast _) (LagrangianClass.comp_tensor (g := (LCobQObj.word a).length) (m := (LCobQObj.word a').length)
    (h := (LCobQObj.word b).length) (n := (LCobQObj.word b').length) (f := (LCobQObj.word a'').length) (k := (LCobQObj.word b'').length)
    u v u' v').symm).trans (LagrangianClass.comp_cast (length_tensor a b).symm
      (length_tensor a' b').symm (length_tensor a'' b'').symm _ _).symm)

end FiniteTypeFoundations

end
