import Canon.Export.FiniteType.IshexagonpairDoublebraiding.Statements
import Canon.Lemmas.Export.FiniteType.DoubleBraiding

/-!
# The double braiding of a hexagon pair: proof
-/

open scoped TensorProduct

namespace Export

/-- The renumbering of the last two legs by reassociation and exchange is the exchange of the
last two legs. -/
theorem assoc_comm_assoc_symm_apply {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (x : (A ⊗[k] A) ⊗[k] A) :
    (((Algebra.TensorProduct.assoc k k k A A A).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm k A A))).trans
        (Algebra.TensorProduct.assoc k k k A A A).symm).toAlgHom x = Hopf.swapLast k A x := by
  induction x with
  | zero => simp
  | tmul y c =>
    induction y with
    | zero => simp
    | tmul a b => simp
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(Δ ⊗ id)(R₂₁ R) = Φ⁻¹ R₃₂ Φ₁₃₂ R₃₁ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` for a hexagon pair.

Route: departs from the older proof of the result, which works in tensor powers of an enveloping
algebra. The calculation is done over any algebra in `Export.comul_doubleBraiding`: the second
hexagon with its legs renumbered cyclically is multiplied by the first. -/
theorem isHexagonPair_doubleBraiding_proved {k : Type*} [CommRing k] {A : Type*} [Ring A]
    [Algebra k A] (Δ : A →ₐ[k] A ⊗[k] A) (R : A ⊗[k] A) (Φ : ((A ⊗[k] A) ⊗[k] A)ˣ)
    (h : IsHexagonPair Δ R Φ) :
    let R₂₁ : A ⊗[k] A := Algebra.TensorProduct.comm k A A R
    let slots13 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A)
    let slots23 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
        (AlgHom.id k A)
    let slots132 : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
      (((Algebra.TensorProduct.assoc k k k A A A).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm k A A))).trans
        (Algebra.TensorProduct.assoc k k k A A A).symm).toAlgHom
    Algebra.TensorProduct.map Δ (AlgHom.id k A) (R₂₁ * R) =
      Φ⁻¹.val * slots23 R₂₁ * slots132 Φ.val * (slots13 R₂₁ * slots13 R) * slots132 Φ⁻¹.val *
        slots23 R * Φ.val := by
  intro R₂₁ slots13 slots23 slots132
  simp only [slots132, assoc_comm_assoc_symm_apply]
  exact comul_doubleBraiding Δ R Φ h.hexagon_fst h.hexagon_snd

end Export
